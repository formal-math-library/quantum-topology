import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPresented
import Canon.Lemmas.SatakeTheory.TorusTorsors.PairZeros

/-!
# The grading of the functions on the unipotent radical by the simple roots

The degrees of the functions on the unipotent radical of a Borel subgroup are combinations of the
simple roots. So the functions are graded by the coefficients of these combinations.

## Main results

* `HopfAlgebra.BorelTorus.exists_simpleGrading`
-/

noncomputable section

universe u

open Function Set

namespace PositiveGradedBialgebra

variable {k H X Y I : Type*} [Field k] [CommRing H] [AddCommGroup X] [AddCommGroup Y] {f : Y →+ X}

section Algebra

variable [Algebra k H] {𝒜 : X → Submodule k H} (hf : Injective f) (h : ∀ x ∉ range f, 𝒜 x = ⊥)

include hf h

/-- Degrees in a subgroup give a grading by this subgroup. -/
theorem isInternal_comp [DecidableEq X] [DecidableEq Y] [GradedAlgebra 𝒜] :
    DirectSum.IsInternal fun y => 𝒜 (f y) := by
  have h₁ := DirectSum.Decomposition.isInternal 𝒜
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨h₁.submodule_iSupIndep.comp hf, top_unique (h₁.submodule_iSup_eq_top.ge.trans ?_)⟩
  refine iSup_le fun x => ?_
  by_cases hx : x ∈ range f
  · obtain ⟨y, rfl⟩ := hx
    exact le_iSup (fun y => 𝒜 (f y)) y
  · exact (h x hx).le.trans bot_le

/-- Tensors of a given degree are sums of tensors with degrees in the subgroup. -/
theorem tensorSpan_comp (y : Y) : tensorSpan 𝒜 (f y) ≤ tensorSpan (fun y => 𝒜 (f y)) y := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, z, hxz, a, ha, b, hb, rfl⟩
  by_cases hx : x ∈ range f
  · by_cases hz : z ∈ range f
    · obtain ⟨x, rfl⟩ := hx
      obtain ⟨z, rfl⟩ := hz
      exact Submodule.subset_span ⟨x, z, hf (by rw [map_add, hxz]), a, ha, b, hb, rfl⟩
    · rw [(Submodule.eq_bot_iff _).1 (h z hz) b hb, TensorProduct.tmul_zero]
      exact zero_mem _
  · rw [(Submodule.eq_bot_iff _).1 (h x hx) a ha, TensorProduct.zero_tmul]
    exact zero_mem _

/-- The decomposable elements are the same for the grading by the subgroup. -/
theorem decomposable_comp (y : Y) :
    decomposable 𝒜 (f y) = decomposable (fun y => 𝒜 (f y)) y := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x, z, hxz, hx₀, hz₀, a, ha, b, hb, rfl⟩
    by_cases hx : x ∈ range f
    · by_cases hz : z ∈ range f
      · obtain ⟨x, rfl⟩ := hx
        obtain ⟨z, rfl⟩ := hz
        exact Submodule.subset_span ⟨x, z, hf (by rw [map_add, hxz]), fun h => hx₀ (by simp [h]),
          fun h => hz₀ (by simp [h]), a, ha, b, hb, rfl⟩
      · rw [(Submodule.eq_bot_iff _).1 (h z hz) b hb, mul_zero]
        exact zero_mem _
    · rw [(Submodule.eq_bot_iff _).1 (h x hx) a ha, zero_mul]
      exact zero_mem _
  · rintro _ ⟨x, z, rfl, hx, hz, a, ha, b, hb, rfl⟩
    exact ⟨f x, f z, (map_add f x z).symm, (map_ne_zero_iff f hf).2 hx,
      (map_ne_zero_iff f hf).2 hz, a, ha, b, hb, rfl⟩

end Algebra

variable [Bialgebra k H] {𝒜 : X → Submodule k H} {deg : X →+ ℤ}

/-- The grading by a subgroup is positive if its degrees are. -/
theorem IsPositiveGrading.comp (hA : IsPositiveGrading deg 𝒜) (hf : Injective f)
    (h : ∀ x ∉ range f, 𝒜 x = ⊥) {d : Y →+ ℤ} (hd : ∀ y ≠ 0, d y ≤ 0 → 𝒜 (f y) = ⊥) :
    IsPositiveGrading d fun y => 𝒜 (f y) where
  comul_mem y a ha := tensorSpan_comp hf h y (hA.comul_mem _ a ha)
  zero_le := by
    rw [map_zero]
    exact hA.zero_le
  eq_bot := hd

namespace Generators

variable [DecidableEq X] (G : Generators (k := k) 𝒜 I)

/-- All degrees are sums of degrees of the generators. -/
theorem eq_bot (hA : IsPositiveGrading deg 𝒜) {S : AddSubmonoid X} (h : ∀ i, G.degree i ∈ S)
    {x : X} (hx : x ∉ S) : 𝒜 x = ⊥ := by
  classical
  refine eq_bot_iff.2 ((G.induction hA (fun x => if x ∈ S then ⊤ else ⊥) ?_ (fun i => ?_)
    (fun y z a ha b hb => ?_) x).trans (if_neg hx).le)
  · rw [if_pos S.zero_mem]; trivial
  · rw [if_pos (h i)]; trivial
  · by_cases hy : y ∈ S
    · by_cases hz : z ∈ S
      · rw [if_pos (S.add_mem hy hz)]; trivial
      · rw [if_neg hz, Submodule.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · rw [if_neg hy, Submodule.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

/-- Generators of the same algebra, with degrees in a subgroup. -/
def comp (hf : Injective f) (h : ∀ x ∉ range f, 𝒜 x = ⊥) {d : I → Y}
    (hd : ∀ i, f (d i) = G.degree i) : Generators (k := k) (fun y => 𝒜 (f y)) I where
  degree := d
  elem := G.elem
  elem_mem i := hd i ▸ G.elem_mem i
  degree_ne_zero i h := G.degree_ne_zero i (by rw [← hd, h, map_zero])
  le_sup y hy := by
    have h₁ : {i | G.degree i = f y} = {i | d i = y} := by
      ext i
      simp [← hd, hf.eq_iff]
    rw [← decomposable_comp hf h, ← h₁]
    exact G.le_sup _ ((map_ne_zero_iff f hf).2 hy)
  exists_form i := by
    obtain ⟨φ, h₁, h₂, h₃⟩ := G.exists_form i
    refine ⟨φ, fun y hy => h₁ _ ?_, ?_, h₃⟩
    · rw [← hd]
      exact hf.ne hy
    · rw [← decomposable_comp hf h, hd]
      exact h₂

end Generators

end PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)

/-- The combination of simple roots with given coefficients. -/
abbrev rootSum : (P.simpleRoots →₀ ℤ) →+ Λ :=
  (Finsupp.linearCombination ℤ ((↑) : P.simpleRoots → Λ)).toAddMonoidHom

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H)

include hG

/-- The simple roots are independent. -/
theorem rootSum_injective : Injective P.rootSum := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have h : LinearIndependent ℤ ((↑) : P.simpleRoots → Λ) := by
    rw [F.simpleRoots_eq hb]
    exact b.linearIndepOn_root.id_image
  exact h

variable [P.radical.IsHopfIdeal k]

/-- **The functions on the unipotent radical are graded by the simple roots**, and generated by one
function for each positive root. -/
theorem exists_simpleGrading [DecidableEq Λ] :
    ∃ (deg : (P.simpleRoots →₀ ℤ) →+ ℤ) (𝒜 : (P.simpleRoots →₀ ℤ) → Submodule k (H ⧸ P.radical))
      (_ : GradedAlgebra 𝒜) (hA : IsPositiveGrading deg 𝒜) (I : Type u) (_ : Fintype I)
      (G : Generators (k := k) 𝒜 I), (∀ α, deg (.single α 1) = 1) ∧
        (∀ x, 𝒜 x = (CharacterAction.conjugation P.isNormalised_radical).grading (P.rootSum x)) ∧
        Function.Injective G.degree ∧ (∀ α, ∃ i, G.degree i = .single α 1) ∧
        (∀ i, deg (G.degree i) = 1 → ∃ α, G.degree i = .single α 1) ∧
        ∀ {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R) (g : Points k _ R),
          (CharacterAction.conjugation P.isNormalised_radical).act t g =
            G.scale hA (t.comp P.rootSum.toMultiplicative) g := by
  obtain ⟨_, I, hI, G, hA, hG₀⟩ := P.exists_generators_radical hG
  let deg : (P.simpleRoots →₀ ℤ) →+ ℤ :=
    (Finsupp.linearCombination ℤ fun _ => (1 : ℤ)).toAddMonoidHom
  have hdeg (α) : deg (.single α 1) = 1 := by simp [deg]
  have hsum (α : P.simpleRoots) : P.rootSum (.single α 1) = α := by simp [rootSum]
  have hcl {x} (hx : x ∈ AddSubmonoid.closure P.simpleRoots) :
      ∃ y, P.rootSum y = x ∧ (y = 0 ∨ 0 < deg y) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact ⟨.single ⟨x, hx⟩ 1, hsum _, .inr (by rw [hdeg]; exact one_pos)⟩
    | zero => exact ⟨0, map_zero _, .inl rfl⟩
    | add x z _ _ hx hz =>
      obtain ⟨x, rfl, hx⟩ := hx
      obtain ⟨z, rfl, hz⟩ := hz
      refine ⟨x + z, map_add _ _ _, ?_⟩
      obtain rfl | hx := hx
      · simpa using hz
      obtain rfl | hz := hz
      · simpa using Or.inr hx
      exact .inr (by rw [map_add]; exact add_pos hx hz)
  have hmem (i) := P.positiveRoots_subset_closure hG (hG₀ i)
  have hf := P.rootSum_injective hG
  have h (x) (hx : x ∉ range P.rootSum) :=
    G.eq_bot hA hmem fun hx' => hx ((hcl hx').imp fun _ => And.left)
  have hpos (y) (hy : y ≠ 0) (hy' : deg y ≤ 0) := G.eq_bot hA hmem fun hy₁ => by
    obtain ⟨z, hz, h⟩ := hcl hy₁
    obtain rfl := hf hz
    exact (h.resolve_left hy).not_ge hy'
  have hbij := P.bijOn_degree hG hA G
  choose d hd hd₀ using fun i => hcl (hmem i)
  have hd₁ (i) : 0 < deg (d i) := (hd₀ i).resolve_left fun h =>
    G.degree_ne_zero i (by rw [← hd, h, map_zero])
  have hone : SetLike.GradedMonoid fun y =>
      (CharacterAction.conjugation P.isNormalised_radical).grading (P.rootSum y) :=
    { one_mem := by
        rw [map_zero]
        exact SetLike.one_mem_graded _
      mul_mem := fun _ _ _ _ ha hb => by
        rw [map_add]
        exact SetLike.mul_mem_graded ha hb }
  have hdegree (i x) : d i = x ↔ G.degree i = P.rootSum x := by rw [← hd, hf.eq_iff]
  let _ : GradedAlgebra fun y =>
      (CharacterAction.conjugation P.isNormalised_radical).grading (P.rootSum y) :=
    { toGradedMonoid := hone
      toDecomposition := (isInternal_comp hf h).chooseDecomposition }
  refine ⟨deg, _, inferInstance, hA.comp hf h hpos, I, hI, G.comp hf h hd, hdeg, fun _ => rfl,
    fun i j hij => hbij.injOn trivial trivial ?_, fun α => ?_, fun i hi => ?_, fun t g => ?_⟩
  · rw [← hd, ← hd]
    exact congrArg _ hij
  · obtain ⟨i, -, hi⟩ := hbij.surjOn (P.simpleRoots_subset α.2)
    exact ⟨i, (hdegree _ _).2 (by rw [hi, hsum])⟩
  · by_contra! hi₀
    have hs : G.degree i ∉ P.simpleRoots := fun hs =>
      hi₀ ⟨_, hs⟩ ((hdegree _ _).2 (hsum ⟨_, hs⟩).symm)
    obtain ⟨x, hx, z, hz, h⟩ :
        ∃ x ∈ P.positiveRoots, ∃ z ∈ P.positiveRoots, x + z = G.degree i := by
      by_contra! h
      exact hs ⟨hG₀ i, h⟩
    obtain ⟨i₁, -, rfl⟩ := hbij.surjOn hx
    obtain ⟨i₂, -, rfl⟩ := hbij.surjOn hz
    have h₁ : d i = d i₁ + d i₂ := (hdegree _ _).2 (by rw [map_add, hd, hd, h])
    have h₂ := hd₁ i₁
    have h₃ := hd₁ i₂
    have h₄ : deg (d i) = 1 := hi
    rw [h₁, map_add] at h₄
    omega
  · refine (G.comp hf h hd).ext_coord (hA.comp hf h hpos) fun i => ?_
    rw [Generators.coord_scale, CharacterAction.act_eq_scale _ G hA]
    refine (G.coord_scale _ _ _ _).trans ?_
    rw [← hd]
    rfl

end HopfAlgebra.BorelTorus
