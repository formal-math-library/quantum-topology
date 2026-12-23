import Canon.Lemmas.Bordism.Higher.FaceExtension
import Canon.Lemmas.Bordism.Higher.FaceRetraction
import Canon.Lemmas.CobordismSingularities.Structured.SheetMoves
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Forgetting the smoothings in length one is a weak homotopy equivalence

For a datum of length one the smoothings along a simplex of frames are the smooth bounded motions
of the finitely many sheets of its fibres that keep them apart.  Such motions extend from the
boundary of a simplex: first as smooth functions, and then, with fresh coordinates that vanish on
the boundary, apart from each other.  So the map that forgets the smoothings lifts against the
inclusions of boundaries.

## Main results

* `StructuredSingularityDatum.exists_extension`: smoothings extend from the boundary.
* `StructuredSingularityDatum.isWeakEquivalence_forgetSmoothing_lengthOne`
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

namespace CobordismSingularities.StructuredSingularityDatum

variable {n l m : ℕ} {X : StructuredSingularityDatum n 1}
  {u : ((∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ X.smoothFrames}
  {β : C(ExtSimplex l, X.TopFrame)} {e : Fin m → C(ExtSimplex l, ℕ → ℝ)}

/-- Smoothings over the boundary are, over the face opposite to a vertex, one motion of the
sheets. -/
theorem exists_face_sheetsMove
    (hu : ∀ (L : SimplexCategoryᵒᵖ) (x : (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).obj L) s,
      (u.app L x).1.1 s = β (ExtSimplex.map (SSet.stdSimplex.asOrderHom x.1) s))
    (he : ∀ s (v : PointVector), ((β s).proj, v) ∈ X.toStructuredShape.linkVectors 0 0 ↔
      ∃ a, v = (e a s, 0)) (i : Fin (l + 1)) :
    ∃ (N : ℕ) (γ : Fin m → (Fin (l + 1) → ℝ) → Fin N → ℝ), (∀ a, ContDiff ℝ ∞ (γ a)) ∧
      (∀ a, ∃ C, ∀ s : ExtSimplex l, ‖γ a s.1‖ ≤ C) ∧
      ∀ (L : SimplexCategoryᵒᵖ) (x : (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).obj L),
        (∀ j, SSet.stdSimplex.asOrderHom x.1 j ≠ i) → (u.app L x).1.2 = sheetsMove
          (fun a s => e a (ExtSimplex.map (SSet.stdSimplex.asOrderHom x.1) s))
          fun a t => γ a (ExtSimplex.pushforward (SSet.stdSimplex.asOrderHom x.1) t) := by
  rcases (Finset.univ.erase i).eq_empty_or_nonempty with hi | hi
  · refine ⟨0, fun _ _ => 0, fun a => contDiff_const, fun a => ⟨0, fun s => by simp⟩,
      fun L x hx => absurd (Finset.mem_erase.2 ⟨hx 0, Finset.mem_univ _⟩) ?_⟩
    rw [hi]
    exact Finset.notMem_empty _
  obtain ⟨ρ, hρ, hfix⟩ := ExtSimplex.exists_retraction hi
  let y : (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).obj (op ⦋l⦌) :=
    ⟨SSet.stdSimplex.objMk ρ, fun h => by
      obtain ⟨j, hj⟩ := h i
      exact Finset.ne_of_mem_erase (hρ j) hj⟩
  let p : X.SmoothFrame l := u.app (op ⦋l⦌) y
  have hp : ∀ s, p.1.1 s = β (ExtSimplex.map ρ s) := hu (op ⦋l⦌) y
  obtain ⟨N, γ, hγ, hb, hpγ⟩ := X.exists_eq_sheetsMove p
    (e := fun a => (e a).comp ⟨ExtSimplex.map ρ, ExtSimplex.continuous_map ρ⟩) fun s v => by
      rw [hp]
      exact he _ v
  refine ⟨N, γ, hγ, hb, fun L x hx => ?_⟩
  have hxρ : ∀ s, ExtSimplex.map ρ (ExtSimplex.map (SSet.stdSimplex.asOrderHom x.1) s) =
      ExtSimplex.map (SSet.stdSimplex.asOrderHom x.1) s := fun s => by
    rw [← ExtSimplex.map_comp]
    exact congrArg (fun f => ExtSimplex.map f s)
      (funext fun j => hfix _ (Finset.mem_erase.2 ⟨hx j, Finset.mem_univ _⟩))
  have hxy : (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).toSSet.map
      (SSet.stdSimplex.objEquiv x.1).op y = x := by
    refine Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_))
    exact OrderHom.ext _ _ (funext fun j =>
      hfix _ (Finset.mem_erase.2 ⟨hx j, Finset.mem_univ _⟩))
  have hux : u.app L x = X.smoothFrames.map (SSet.stdSimplex.objEquiv x.1).op p := by
    conv_lhs => rw [← hxy]
    exact ConcreteCategory.congr_hom (u.naturality (SSet.stdSimplex.objEquiv x.1).op) y
  rw [hux]
  show p.1.2.spatial (SSet.stdSimplex.asOrderHom x.1) = _
  rw [hpγ]
  funext j
  ext w
  refine exists_congr fun a => and_congr_left fun _ => ?_
  show w.1.2 = (e a (ExtSimplex.map ρ (ExtSimplex.map _ w.1.1)), 0) ↔ _
  rw [hxρ]

/-- A motion of the sheets determines the places. -/
theorem eq_of_sheetsMove_eq {N N' : ℕ} {e : Fin m → ExtSimplex l → ℕ → ℝ}
    (hinj : ∀ s, Function.Injective fun a => e a s) {γ : Fin m → (Fin (l + 1) → ℝ) → Fin N → ℝ}
    {γ' : Fin m → (Fin (l + 1) → ℝ) → Fin N' → ℝ} (h : sheetsMove e γ = sheetsMove e γ')
    (a : Fin m) (s : ExtSimplex l) : extendZero N (γ a s.1) = extendZero N' (γ' a s.1) := by
  have h1 : ((s, (e a s, 0)), (extendZero N (γ a s.1), 0)) ∈ sheetsMove e γ 0 := ⟨a, rfl, rfl⟩
  rw [h] at h1
  obtain ⟨b, h2, h3⟩ := h1
  obtain rfl : a = b := hinj s (congrArg Prod.fst h2 :)
  exact congrArg Prod.fst h3

/-- A smoothing keeps the sheets apart and off the slots of bordisms. -/
theorem injective_and_free_of_isSmoothing {N : ℕ} {e : Fin m → ExtSimplex l → ℕ → ℝ}
    (hinj : ∀ s, Function.Injective fun a => e a s)
    {γ : Fin m → (Fin (l + 1) → ℝ) → Fin N → ℝ} (h : X.IsSmoothing β (sheetsMove e γ))
    (s : ExtSimplex l) : (Function.Injective fun a => γ a s.1) ∧
      ∀ a q, extendZero N (γ a s.1) (bodySlot 0 q) = 0 := by
  obtain ⟨σ, hS, -, hσ, hfree, -⟩ := h.1 0
  have key : ∀ a, (s, ((e a s, 0) : PointVector)) ∈ X.smoothingDomain β 0 ∧
      σ (s, (e a s, 0)) = (extendZero N (γ a s.1), 0) := fun a => by
    have h1 : ((s, (e a s, 0)), (extendZero N (γ a s.1), 0)) ∈ sheetsMove e γ 0 := ⟨a, rfl, rfl⟩
    rw [hS] at h1
    obtain ⟨p, hp, h2⟩ := h1
    obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 h2
    exact ⟨hp, h3⟩
  refine ⟨fun a b hab => ?_, fun a q => ?_⟩
  · have h1 := hσ (key a).1 (key b).1 (Prod.ext rfl (((key a).2.trans (by
      rw [show γ a s.1 = γ b s.1 from hab])).trans (key b).2.symm))
    exact hinj s (congrArg (fun p => p.2.1) h1 :)
  · have h1 := (hfree _ (key a).1 q).1
    rwa [(key a).2] at h1

/-- A point of two faces of the extended simplex is fixed by a simplex of the boundary that
misses the two opposite vertices. -/
theorem exists_boundary_map_eq {i j : Fin (l + 1)} {s : ExtSimplex l} (hi : s.1 i = 0)
    (hj : s.1 j = 0) :
    ∃ x : (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).obj (op ⦋l⦌),
      (∀ k, SSet.stdSimplex.asOrderHom x.1 k ≠ i) ∧ (∀ k, SSet.stdSimplex.asOrderHom x.1 k ≠ j) ∧
        ExtSimplex.map (SSet.stdSimplex.asOrderHom x.1) s = s := by
  have hA : ((Finset.univ.erase i).erase j).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ k, s.1 k = 0 := fun k => by
      by_contra hk
      refine Finset.notMem_empty k (h ▸ Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_,
        Finset.mem_univ k⟩⟩)
      · rintro rfl
        exact hk hj
      · rintro rfl
        exact hk hi
    have h1 := s.2
    simp [h0] at h1
  obtain ⟨ρ, hρ, hfix⟩ := ExtSimplex.exists_retraction hA
  have hρj : ∀ k, ρ k ≠ j := fun k => Finset.ne_of_mem_erase (hρ k)
  have hρi : ∀ k, ρ k ≠ i := fun k => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hρ k))
  refine ⟨⟨SSet.stdSimplex.objMk ρ, fun h => ?_⟩, hρi, hρj,
    ExtSimplex.map_retraction hρ hfix fun k hk => ?_⟩
  · obtain ⟨k, hk⟩ := h i
    exact hρi k hk
  · by_contra h0
    refine hk (Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ k⟩⟩)
    · rintro rfl
      exact h0 hj
    · rintro rfl
      exact h0 hi

/-- **Extension of smoothings**: smoothings over the boundary of a simplex of frames extend to
it. -/
theorem exists_extension
    (hu : ∀ (L : SimplexCategoryᵒᵖ) (x : (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).obj L) s,
      (u.app L x).1.1 s = β (ExtSimplex.map (SSet.stdSimplex.asOrderHom x.1) s)) :
    ∃ p : X.SmoothFrame l, p.1.1 = β ∧
      ∀ (L : SimplexCategoryᵒᵖ) (x : (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).obj L),
        X.smoothFrames.map (SSet.stdSimplex.objEquiv x.1).op p = u.app L x := by
  classical
  obtain ⟨m, e, hinj, he⟩ := X.exists_sheets β
  choose N γ hγ hb hx using exists_face_sheetsMove hu he
  -- the motions agree where two faces meet, and keep the sheets apart and off the slots
  have hagree : ∀ i j (s : ExtSimplex l), s.1 i = 0 → s.1 j = 0 → ∀ a,
      extendZero (N i) (γ i a s.1) = extendZero (N j) (γ j a s.1) := by
    intro i j s hi hj a
    obtain ⟨x, hxi, hxj, hxs⟩ := exists_boundary_map_eq hi hj
    have h := eq_of_sheetsMove_eq (fun t => hinj _) ((hx i _ x hxi).symm.trans (hx j _ x hxj)) a s
    have hs : ExtSimplex.pushforward (SSet.stdSimplex.asOrderHom x.1) s.1 = s.1 :=
      congrArg Subtype.val hxs
    rwa [hs] at h
  have hgood : ∀ i (s : ExtSimplex l), s.1 i = 0 → (Function.Injective fun a => γ i a s.1) ∧
      ∀ a q, extendZero (N i) (γ i a s.1) (bodySlot 0 q) = 0 := by
    intro i s hi
    obtain ⟨x, hxi, -, hxs⟩ := exists_boundary_map_eq hi hi
    have h := injective_and_free_of_isSmoothing (fun t => hinj _) (hx i _ x hxi ▸ (u.app _ x).2) s
    have hs : ExtSimplex.pushforward (SSet.stdSimplex.asOrderHom x.1) s.1 = s.1 :=
      congrArg Subtype.val hxs
    rwa [hs] at h
  let M := Finset.univ.sup N
  have hM : ∀ i, N i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  obtain ⟨g, hg, ⟨C, hC⟩, hgγ⟩ := ExtSimplex.exists_smooth_extension
    (fun i x a => padCLM (N i) M (γ i a x)) (fun i => contDiff_pi.2 fun a =>
      (padCLM (N i) M).contDiff.comp (hγ i a))
    (fun i => by
      choose B hB using hb i
      refine ⟨∑ a, ‖padCLM (N i) M‖ * |B a|, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2
        fun a => ?_⟩
      refine ((padCLM (N i) M).le_opNorm _).trans (le_trans ?_ (Finset.single_le_sum
        (f := fun a => ‖padCLM (N i) M‖ * |B a|) (fun a _ => by positivity) (Finset.mem_univ a)))
      gcongr
      exact (hB a s).trans (le_abs_self _))
    fun i j s hi hj => funext fun a => extendZero_injective M (by
      rw [extendZero_padCLM (hM i), extendZero_padCLM (hM j)]
      exact hagree i j s hi hj a)
  obtain ⟨b, hbs, ⟨C', hC'⟩, hb0⟩ := ExtSimplex.exists_smooth_faceFunction l
  let R := 2 * M + 2 * m
  let fresh : Fin m → Fin R := fun a => ⟨2 * M + 2 * a, by omega⟩
  let κ : (Fin M → ℝ) →L[ℝ] (Fin R → ℝ) := ContinuousLinearMap.pi fun k : Fin R =>
    if h : (k : ℕ) < M ∧ ∀ q, bodySlot 0 q ≠ k then ContinuousLinearMap.proj (⟨k, h.1⟩ : Fin M)
    else 0
  have hκ : ∀ v : Fin M → ℝ, (∀ q, extendZero M v (bodySlot 0 q) = 0) →
      extendZero R (κ v) = extendZero M v := by
    intro v hv
    funext k
    by_cases hk : k < M ∧ ∀ q, bodySlot 0 q ≠ k
    · have hR : k < R := by omega
      simp [extendZero, κ, hR, hk]
    · have h0 : extendZero M v k = 0 := by
        by_cases hkM : k < M
        · obtain ⟨q, rfl⟩ : ∃ q, bodySlot 0 q = k := by
            by_contra hq
            exact hk ⟨hkM, fun q h => hq ⟨q, h⟩⟩
          exact hv q
        · simp [extendZero, hkM]
      rw [h0]
      by_cases hR : k < R <;> simp [extendZero, κ, hR, hk]
  let h : Fin m → (Fin (l + 1) → ℝ) → Fin R → ℝ := fun a x =>
    κ (g x a) + b x • Pi.single (fresh a) 1
  have hh : ∀ i (s : ExtSimplex l), s.1 i = 0 → ∀ a,
      extendZero R (h a s.1) = extendZero (N i) (γ i a s.1) := by
    intro i s hi a
    have h1 : b s.1 = 0 := (hb0 s.1).2 ⟨i, hi⟩
    have h2 : extendZero M (g s.1 a) = extendZero (N i) (γ i a s.1) := by
      rw [hgγ i s hi]
      exact extendZero_padCLM (hM i) _
    simp only [h, h1, zero_smul, add_zero]
    rw [hκ _ fun q => by rw [h2]; exact (hgood i s hi).2 a q, h2]
  have hsmooth : X.IsSmoothing β (sheetsMove (fun a => e a) h) := by
    refine X.isSmoothing_sheetsMove hinj he (fun a => ?_) (fun a => ?_) (fun s a a' haa' => ?_)
      fun a s q => ?_
    · exact (κ.contDiff.comp ((contDiff_apply ℝ _ a).comp hg)).add (hbs.smul contDiff_const)
    · refine ⟨‖κ‖ * C + C' * ‖(Pi.single (fresh a) 1 : Fin R → ℝ)‖, fun s =>
        (norm_add_le _ _).trans (add_le_add ((κ.le_opNorm _).trans ?_) ?_)⟩
      · exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ a).trans (hC s)) (norm_nonneg _)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC' s) (norm_nonneg _)
    · by_cases hb : b s.1 = 0
      · obtain ⟨i, hi⟩ := (hb0 s.1).1 hb
        refine (hgood i s hi).1 (extendZero_injective (N i) ?_)
        rw [← hh i s hi, ← hh i s hi]
        exact congrArg _ haa'
      · by_contra hne
        have hf : fresh a ≠ fresh a' := fun h' => hne (Fin.ext (by
          have := congrArg Fin.val h'
          simp only [fresh] at this
          omega))
        have h1 := congrFun haa' (fresh a)
        have h2 : ∀ v, κ v (fresh a) = 0 := fun v => by
          have : ¬ 2 * M + 2 * (a : ℕ) < M := by omega
          simp [κ, fresh, this]
        simp [h, h2, Pi.single_eq_of_ne hf, hb] at h1
    · by_cases hk : bodySlot 0 q < R
      · have hf : (⟨bodySlot 0 q, hk⟩ : Fin R) ≠ fresh a := fun h' => by
          have := congrArg Fin.val h'
          simp only [fresh, bodySlot] at this
          omega
        have h2 : κ (g s.1 a) ⟨bodySlot 0 q, hk⟩ = 0 := by
          simp only [κ, ContinuousLinearMap.coe_pi']
          rw [dif_neg fun h => h.2 q rfl]
          rfl
        simp [extendZero, hk, h, h2, Pi.single_eq_of_ne hf]
      · simp [extendZero, hk]
  refine ⟨⟨(β, sheetsMove (fun a => e a) h), hsmooth⟩, rfl, fun L x => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, SSet.stdSimplex.asOrderHom x.1 j ≠ i := by
    by_contra hcon
    push Not at hcon
    exact x.2 hcon
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => (hu L x s).symm) ?_)
  rw [hx i L x hi]
  funext j
  ext w
  refine exists_congr fun a => and_congr Iff.rfl ?_
  exact Iff.of_eq (congrArg (fun v => w.2 = (v, 0)) (hh i (ExtSimplex.map
    (SSet.stdSimplex.asOrderHom x.1) w.1.1) (ExtSimplex.map_apply_eq_zero hi _) a))

variable (X) in
/-- Forgetting the smoothings in length one lifts against the inclusions of boundaries. -/
theorem hasLiftingProperty_forgetSmoothing (l : ℕ) :
    HasLiftingProperty (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).ι X.forgetSmoothing where
  sq_hasLift {u v} sq := by
    have hv : ∀ (L : SimplexCategoryᵒᵖ) (x : (Δ[l] : SSet.{0}).obj L), v.app L x =
        X.singularFrames.map (SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv v) := fun L x => by
      conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply v]
      rfl
    obtain ⟨p, hp, hpu⟩ := exists_extension (u := u) (β := SSet.yonedaEquiv v) fun L x s => by
      have h : (u ≫ X.forgetSmoothing).app L x = v.app L x.1 := by
        rw [sq.w]
        rfl
      exact congrArg (fun f : C(ExtSimplex L.unop.len, X.TopFrame) => f s) (h.trans (hv L x.1))
    let q : X.smoothFrames _⦋l⦌ := p
    refine ⟨⟨⟨SSet.yonedaEquiv.symm q, ?_, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    · ext L x
      exact hpu L x
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hp

variable (X) in
/-- Forgetting the smoothings in length one lifts against all monomorphisms. -/
theorem rlp_forgetSmoothing_lengthOne :
    (MorphismProperty.monomorphisms SSet.{0}).rlp X.forgetSmoothing := by
  have h := X.hasLiftingProperty_forgetSmoothing
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  exact h l

variable (X) in
/-- **Forgetting the smoothings is a weak homotopy equivalence** for every datum of length one. -/
theorem isWeakEquivalence_forgetSmoothing_lengthOne : IsWeakEquivalence X.forgetSmoothing :=
  isWeakEquivalence_of_rlp_monomorphisms X.rlp_forgetSmoothing_lengthOne

end CobordismSingularities.StructuredSingularityDatum
