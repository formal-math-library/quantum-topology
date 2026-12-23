import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SplitTorus
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.UnipotentCharacters

/-!
# The unipotent characters of `GL₂` over the field with two elements

Over a field `k` of characteristic two, let Frobenius square the entries of the matrices. A matrix
`y` for which `y⁻¹ F(y)` has determinant one has determinant one itself. So the finite group
`GL₂(𝔽₂)` and the Deligne–Lusztig varieties of `GL₂` are those of `SL₂`.

* `unipotentCharacters_eq`: the unipotent characters are the trivial and the Steinberg character.
* `induction_one`, `induction_character`: the functions induced from the stable maximal tori.
-/

noncomputable section

open HopfAlgebra HopfPoint Matrix ComplementaryLemmas.DeligneLusztig

namespace ComplementaryLemmas.GLTwoFrobenius

variable (k : Type) [Field k] [CharP k 2]

/-- The inclusion of `SL₂` in `GL₂`. -/
theorem isLangInclusion_toGL : IsLangInclusion (squareEntries k)
    (GeneralLinearGroup.map (_root_.frobenius k 2)) SpecialLinearGroup.toGL where
  injective := SpecialLinearGroup.toGL_injective
  map_apply _ := Units.ext rfl
  mem_range y := by
    rintro ⟨s, hs⟩
    have h1 : y.1.det ^ 2 = y.1.det := by
      have h := congrArg (fun g : GL (Fin 2) k ↦ g.1.det) (eq_inv_mul_iff_mul_eq.1 hs)
      refine ((_root_.frobenius k 2).map_det y.1).trans (h.symm.trans ?_)
      change (y.1 * s.1).det = _
      rw [det_mul, s.2, mul_one]
    have h0 : y.1.det ≠ 0 := (y.isUnit.map detMonoidHom).ne_zero
    exact ⟨⟨y.1, mul_left_cancel₀ h0 (by linear_combination h1)⟩, Units.ext rfl⟩

/-- The inclusion of `SL₂(k)` in the points of `GL₂`. -/
def inclusion : SpecialLinearGroup (Fin 2) k →* Points k (GLTwo k) k :=
  (pointsEquiv k k).toMonoidHom.comp SpecialLinearGroup.toGL

theorem isLangInclusion_inclusion :
    IsLangInclusion (squareEntries k) (pointsEnd (frobenius k 2 1) k) (inclusion k) :=
  (isLangInclusion_toGL k).comp (.of_equiv (pointsEquiv k k) fun x ↦ by
    rw [pointsEnd_pointsEquiv, iterateFrobenius_one])

instance : Finite ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) :=
  .of_equiv _ (isLangInclusion_inclusion k).fixedEquiv.toEquiv

variable {k}

/-- The preimage of a conjugate of a subgroup under a homomorphism. -/
theorem comap_map_conj {G G' : Type*} [Group G] [Group G'] (ι : G →* G') (D : Subgroup G') (x : G) :
    (D.map (MulAut.conj (ι x)).toMonoidHom).comap ι =
      (D.comap ι).map (MulAut.conj x).toMonoidHom := by
  ext g
  rw [Subgroup.mem_comap, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, Subgroup.mem_comap]
  refine iff_of_eq (congrArg (· ∈ D) ?_)
  simp [MulAut.conj_symm_apply]

variable [IsAlgClosed k]

/-- The stable maximal tori of `GL₂` and the unipotent radicals of their Borel subgroups, by those
of `SL₂`. -/
theorem exists_comap_torus_eq (T : FrobeniusTorus (frobenius k 2 1)) :
    ∃ x, (squareEntries k x = x ∨ squareEntries k x = x * SLTwoFrobenius.weyl) ∧
      T.torus.comap (inclusion k) =
        SLTwoFrobenius.diagHom.range.map (MulAut.conj x).toMonoidHom ∧
      T.radical =
        (SLTwoFrobenius.upperHom.range.map (MulAut.conj x).toMonoidHom).map (inclusion k) := by
  obtain ⟨x, hx, hT, hU⟩ := exists_conj_of_frobeniusTorus le_rfl T
  rw [iterateFrobenius_one] at hx
  refine ⟨x, hx, ?_, ?_⟩
  · have hD : (diagonalTorus k).comap SpecialLinearGroup.toGL = SLTwoFrobenius.diagHom.range :=
      Subgroup.ext fun g ↦ mem_diagonalTorus.trans (SLTwoFrobenius.exists_diagHom_eq_iff g).symm
    rw [hT, inclusion, ← Subgroup.comap_comap, Subgroup.comap_map_eq_self_of_injective,
      comap_map_conj, hD]
    exact (pointsEquiv k k).injective
  · rw [hU, inclusion, ← Subgroup.map_map]
    congr 1
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext z : 1
    simp

variable (K : Type) [Field K] [CharZero K]

/-- A stable maximal torus of `GL₂` has one or three fixed points, and it induces the sum or the
difference of the trivial and the Steinberg character. -/
theorem induction_one (T : FrobeniusTorus (frobenius k 2 1)) :
    Nat.card T.fixed = 1 ∧ (T.induction K fun _ ↦ 1) = valuesByOrder 3 1 0 ∨
      Nat.card T.fixed = 3 ∧ (T.induction K fun _ ↦ 1) = valuesByOrder (-1) 1 2 := by
  obtain ⟨x, hx, hT, hU⟩ := exists_comap_torus_eq T
  have h := deligneLusztigInduction_one (isLangInclusion_inclusion k) K hx hT
  rwa [← hU] at h

variable {K} in
/-- A torus of `GL₂` with a nontrivial character of its finite group has three fixed points, and the
character induces minus the sign character. -/
theorem induction_character (T : FrobeniusTorus (frobenius k 2 1)) {θ : T.fixed →* Kˣ}
    (hθ : θ ≠ 1) :
    Nat.card T.fixed = 3 ∧ (T.induction K fun g ↦ θ g) = valuesByOrder (-1) 1 (-1) := by
  obtain ⟨x, hx, hT, hU⟩ := exists_comap_torus_eq T
  have h := deligneLusztigInduction_of_ne_one (isLangInclusion_inclusion k) hx hT hθ
  rwa [← hU] at h

/-- The unipotent characters of `GL₂` over the field with two elements are the trivial character and
the Steinberg character. -/
theorem unipotentCharacters_eq [IsAlgClosed K] :
    DeligneLusztigDatum.unipotentCharacters (frobenius k 2 1) K =
      {fun _ ↦ 1, valuesByOrder 2 0 (-1)} :=
  have : Nonempty (FrobeniusTorus (frobenius k 2 1)) := ⟨splitTorus k 2 1⟩
  unipotentCharacters_eq_of_forall
    ((fixedEquiv k).trans (isLangInclusion_inclusion k).fixedEquiv) K fun T ↦
      (induction_one K T).imp And.right And.right

end ComplementaryLemmas.GLTwoFrobenius
