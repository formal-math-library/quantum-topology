import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Induction

/-!
# Deligne–Lusztig induction along inclusions

Let `ι : G → G'` be an injective homomorphism that commutes with endomorphisms `F` and `F'`, such
that every `y` with `y⁻¹ F'(y)` in the image lies in the image. This holds for an isomorphism, and
for the inclusion of `SL₂` in `GL₂` over the field with two elements. Then the Deligne–Lusztig
varieties, traces and inductions of `G` and `G'` agree. The trace of a pair `(g, l)` also does not
change when `g` is replaced by a conjugate in `G^F`.
-/

noncomputable section

namespace ComplementaryLemmas

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G''] {F : G →* G} {F' : G' →* G'}
  {F'' : G'' →* G''}

/-- An injective homomorphism that commutes with the endomorphisms `F` and `F'`, with an image that
contains every `y` for which it contains `y⁻¹ F'(y)`. -/
structure IsLangInclusion (F : G →* G) (F' : G' →* G') (ι : G →* G') : Prop where
  injective : Function.Injective ι
  map_apply (x : G) : ι (F x) = F' (ι x)
  mem_range (y : G') : y⁻¹ * F' y ∈ ι.range → y ∈ ι.range

namespace IsLangInclusion

theorem of_equiv (e : G ≃* G') (he : ∀ x, e (F x) = F' (e x)) :
    IsLangInclusion F F' (e : G →* G') where
  injective := e.injective
  map_apply := he
  mem_range y _ := ⟨e.symm y, e.apply_symm_apply y⟩

variable {ι : G →* G'} (h : IsLangInclusion F F' ι)

include h

theorem comp {κ : G' →* G''} (h' : IsLangInclusion F' F'' κ) :
    IsLangInclusion F F'' (κ.comp ι) where
  injective := h'.injective.comp h.injective
  map_apply x := (congrArg κ (h.map_apply x)).trans (h'.map_apply _)
  mem_range y hy := by
    obtain ⟨x, hx⟩ := hy
    obtain ⟨z, rfl⟩ := h'.mem_range y ⟨ι x, hx⟩
    have hz : z⁻¹ * F' z = ι x := by
      refine h'.injective ?_
      rw [map_mul, map_inv, h'.map_apply]
      exact hx.symm
    obtain ⟨w, rfl⟩ := h.mem_range z ⟨x, hz.symm⟩
    exact ⟨w, rfl⟩

variable (U : Subgroup G)

theorem mem_deligneLusztigVariety_iff {x : G} :
    ι x ∈ F'.deligneLusztigVariety (U.map ι) ↔ x ∈ F.deligneLusztigVariety U := by
  simp only [MonoidHom.deligneLusztigVariety, Set.mem_ofPred_eq, MonoidHom.langMap, ← h.map_apply,
    ← map_inv, ← map_mul]
  exact Subgroup.mem_map_iff_mem h.injective

theorem deligneLusztigFixedPoints_eq (g l : G) (n : ℕ) :
    deligneLusztigFixedPoints F' (U.map ι) (ι g) (ι l) n = deligneLusztigFixedPoints F U g l n := by
  have hι (x : G) : x ∈ F.deligneLusztigVariety U ∧ g * F^[n] x * l = x ↔
      ι x ∈ F'.deligneLusztigVariety (U.map ι) ∧ ι g * F'^[n] (ι x) * ι l = ι x := by
    have hn : ι (F^[n] x) = F'^[n] (ι x) := Function.Semiconj.iterate_right h.map_apply n x
    rw [h.mem_deligneLusztigVariety_iff, ← hn, ← map_mul, ← map_mul, h.injective.eq_iff]
  refine (Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨ι x.1, (hι x.1).1 x.2⟩) ⟨?_, ?_⟩)).symm
  · intro x y hxy
    exact Subtype.ext (h.injective (congrArg Subtype.val hxy))
  · rintro ⟨y, hy⟩
    obtain ⟨u, -, hu⟩ := hy.1
    obtain ⟨x, rfl⟩ := h.mem_range y ⟨u, hu⟩
    exact ⟨⟨x, (hι x).2 hy⟩, rfl⟩

theorem minimalPeriod_eq :
    Function.minimalPeriod (Subgroup.map F') (U.map ι) =
      Function.minimalPeriod (Subgroup.map F) U := by
  have hs : Function.Semiconj (Subgroup.map ι) (Subgroup.map F) (Subgroup.map F') := fun V ↦ by
    rw [Subgroup.map_map, Subgroup.map_map]
    exact congrArg (V.map ·) (MonoidHom.ext h.map_apply)
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n ↦ ?_
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hs.iterate_right n U,
    (Subgroup.map_injective h.injective).eq_iff]
  rfl

theorem deligneLusztigTrace_eq (g l : G) :
    deligneLusztigTrace F' (U.map ι) (ι g) (ι l) = deligneLusztigTrace F U g l := by
  simp only [deligneLusztigTrace, h.deligneLusztigFixedPoints_eq, h.minimalPeriod_eq]

omit h

/-- The isomorphism of the groups of the fixed points. -/
def fixedEquiv (h : IsLangInclusion F F' ι) :
    F.eqLocus (MonoidHom.id G) ≃* F'.eqLocus (MonoidHom.id G') :=
  MulEquiv.ofBijective ((ι.comp (Subgroup.subtype _)).codRestrict (F'.eqLocus (MonoidHom.id G'))
      fun x ↦ (h.map_apply x.1).symm.trans (congrArg ι x.2)) <| by
    refine ⟨fun x y hxy ↦ Subtype.ext (h.injective (congrArg Subtype.val hxy)), fun y ↦ ?_⟩
    have hy : F' y.1 = y.1 := y.2
    obtain ⟨x, hx⟩ := h.mem_range y.1 (by rw [hy, inv_mul_cancel]; exact one_mem _)
    exact ⟨⟨x, h.injective (by rw [h.map_apply, hx, hy]; exact hx.symm)⟩, Subtype.ext hx⟩

variable (L : Subgroup G')

/-- The bijection of the fixed points in a subgroup and in its preimage. -/
def fixedComapEquiv (h : IsLangInclusion F F' ι) :
    (L.comap ι).subgroupOf (F.eqLocus (MonoidHom.id G)) ≃
      L.subgroupOf (F'.eqLocus (MonoidHom.id G')) :=
  h.fixedEquiv.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl

end IsLangInclusion

/-- Deligne–Lusztig induction as a sum over the fixed points in the Levi subgroup. -/
theorem deligneLusztigInduction_apply {U L : Subgroup G} (K : Type*) [Field K]
    [Finite (F.eqLocus (MonoidHom.id G))] [i : Fintype (L.subgroupOf (F.eqLocus (MonoidHom.id G)))]
    (θ : L.subgroupOf (F.eqLocus (MonoidHom.id G)) → K) (g : F.eqLocus (MonoidHom.id G)) :
    deligneLusztigInduction F U L K θ g =
      (Fintype.card (L.subgroupOf (F.eqLocus (MonoidHom.id G))) : K)⁻¹ *
        ∑ l, (deligneLusztigTrace F U g (l⁻¹).1 : K) * θ l := by
  obtain rfl : i = Fintype.ofFinite _ := Subsingleton.elim _ _
  rfl

/-- Deligne–Lusztig induction along an inclusion. -/
theorem IsLangInclusion.deligneLusztigInduction_eq {ι : G →* G'} (h : IsLangInclusion F F' ι)
    (U : Subgroup G) (L : Subgroup G') (K : Type*) [Field K]
    [Finite (F.eqLocus (MonoidHom.id G))] [Finite (F'.eqLocus (MonoidHom.id G'))]
    (θ : L.subgroupOf (F'.eqLocus (MonoidHom.id G')) → K) (g : F.eqLocus (MonoidHom.id G)) :
    deligneLusztigInduction F' (U.map ι) L K θ (h.fixedEquiv g) =
      deligneLusztigInduction F U (L.comap ι) K (θ ∘ h.fixedComapEquiv L) g := by
  let _ := Fintype.ofFinite ((L.comap ι).subgroupOf (F.eqLocus (MonoidHom.id G)))
  let _ := Fintype.ofFinite (L.subgroupOf (F'.eqLocus (MonoidHom.id G')))
  rw [deligneLusztigInduction_apply, deligneLusztigInduction_apply,
    ← Fintype.card_congr (h.fixedComapEquiv L)]
  congr 1
  refine (Fintype.sum_equiv (h.fixedComapEquiv L) _ _ fun l ↦ ?_).symm
  exact congrArg (fun n : ℤ ↦ (n : K) * θ (h.fixedComapEquiv L l))
    ((h.deligneLusztigTrace_eq U g.1 (l⁻¹).1).symm.trans
      (congrArg (deligneLusztigTrace F' _ _) (map_inv ι l.1.1)))

/-- The trace is a class function of `g ∈ G^F`. -/
theorem deligneLusztigTrace_conj {U : Subgroup G} {h : G} (hh : F h = h) (g l : G) :
    deligneLusztigTrace F U (h * g * h⁻¹) l = deligneLusztigTrace F U g l := by
  refine congrArg lefschetzNumber (funext fun n ↦ ?_)
  refine (Nat.card_congr ((Equiv.mulLeft h).subtypeEquiv fun x ↦ ?_)).symm
  refine and_congr ?_ ?_
  · simp [MonoidHom.deligneLusztigVariety, MonoidHom.langMap, hh, mul_assoc]
  · rw [Equiv.coe_mulLeft, iterate_map_mul, Function.iterate_fixed hh]
    simp [mul_assoc]

end ComplementaryLemmas
