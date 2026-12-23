import Canon.Lemmas.ConformalNet.Duality.Decomposition
import Canon.Lemmas.ConformalNet.Duality.Saddle
import Canon.Lemmas.ConformalNet.MuIndexFinite
import Canon.Lemmas.Subfactor.RepresentedInclusion

/-!
# The μ-index of an irreducible summand of a fully dualizable net

On a dualizable counit sector the representation of a long interval `J` carries the relative
commutant of its middle third into the commutant of the upper half, and the algebra of its outer
thirds onto the image of the lower half. So the complete inequality of the triangle equation
gives, in the corner of an irreducible summand, an expectation of finite index between the two,
and with it a finite μ-index.

## Main results

* `ConformalNet.Net.IsConformal.commute_of_commute_thirds`: centrality tested on three pieces.
* `ConformalNet.Net.CentralFamily.muIndex_summand_ne_top`: the finite μ-index of a summand.
-/

open Set VonNeumannAlgebra TopologicalSpace
open scoped InnerProductSpace ENNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A : Net}

/-- An operator that commutes with the images of three consecutive pieces of an interval commutes
with the whole algebra of the interval. -/
theorem IsConformal.commute_of_commute_thirds (hA : A.IsConformal) {J L C R : Interval}
    (l : Interval.Emb L J) (c : Interval.Emb C J) (r : Interval.Emb R J)
    (hl : ∀ t, (l t : ℝ) = t) (hc : ∀ t, (c t : ℝ) = t) (hr : ∀ t, (r t : ℝ) = t)
    (hLlo : L.lo = J.lo) (hLC : L.hi = C.lo) (hCR : C.hi = R.lo) (hRhi : R.hi = J.hi)
    {T : (A.alg J).space →L[ℂ] (A.alg J).space} (hTl : ∀ x, Commute T (A.map l x).1)
    (hTc : ∀ x, Commute T (A.map c x).1) (hTr : ∀ x, Commute T (A.map r x).1)
    (y : (A.alg J).Elements) : Commute T y.1 := by
  have hLC' := L.lt
  have hC' := C.lt
  have hR' := R.lt
  let K : Interval := ⟨J.lo, C.hi, by linarith⟩
  let l₁ : Interval.Emb L K := Interval.Emb.incl hLlo.ge (show L.hi ≤ C.hi by linarith)
  let c₁ : Interval.Emb C K := Interval.Emb.incl (show J.lo ≤ C.lo by linarith) le_rfl
  let k : Interval.Emb K J := Interval.Emb.incl le_rfl (show C.hi ≤ J.hi by linarith)
  have hmem : ∀ {I : Interval} (f : Interval.Emb I J), (∀ x, Commute T (A.map f x).1) →
      ∀ x, (A.map f x).1 ∈ ofCommutant {T} := fun {I} f h x => mem_ofCommutant.2 fun g hg => by
    obtain rfl : g = T := hg
    refine ⟨(h x).eq, ?_⟩
    have h2 := congrArg star (h (star x)).eq
    rw [A.map_star, star_mul, star_mul] at h2
    simpa only [StarMemClass.coe_star, star_star] using h2.symm
  have hK : ∀ x, (A.map k x).1 ∈ ofCommutant {T} := by
    intro x
    refine IsNormalMap.apply_mem_of_generators
      (hA.le_generated l₁ c₁ (by
        rw [Interval.Emb.range_incl, Interval.Emb.range_incl, hLC, Interval.carrier]
        exact Icc_union_Icc_eq_Icc (by linarith) hC'.le |>.trans (by rw [hLlo])))
      (A.normalMapHom k (Interval.Emb.isPreserving_incl _ _)).rep
      (A.normalMapHom k (Interval.Emb.isPreserving_incl _ _)).isNormal _ ?_ x
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · refine ⟨A.map l₁ z, rfl, ?_⟩
      show (A.map k (A.map l₁ z)).1 ∈ _
      rw [A.map_map_eq k l₁ l (fun t => (hl t).symm)]
      exact hmem l hTl z
    · refine ⟨A.map c₁ z, rfl, ?_⟩
      show (A.map k (A.map c₁ z)).1 ∈ _
      rw [A.map_map_eq k c₁ c (fun t => (hc t).symm)]
      exact hmem c hTc z
  have hrange : r.range = Icc C.hi J.hi := by
    rw [show r = Interval.Emb.incl (I := R) (J := J) (by linarith) hRhi.le from
      Interval.Emb.ext (funext fun t => Subtype.ext (hr t)), Interval.Emb.range_incl, hCR, hRhi]
  have hle : (A.alg J).alg ≤ ofCommutant {T} := fun z hz => by
    refine generated_le ?_ (hA.le_generated k r (by
      rw [Interval.Emb.range_incl, hrange]
      exact Icc_union_Icc_eq_Icc (by linarith) (by linarith)) hz)
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [hK x, hmem r hTr x]
  exact (mem_ofCommutant.1 (hle y.2) T rfl).1

namespace CentralFamily

open Saddle

variable {T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T Net.trivial}
  {r' : BicolouredNet Net.trivial T}

/-- **An irreducible summand of a fully dualizable net has finite μ-index**: the counit of the
evaluation defect being dualizable, and the algebras of the summand being scalar or infinite. -/
theorem muIndex_summand_ne_top (hA : A.IsConformal) (P : CentralFamily A)
    (hirr : P.summand.IsIrreducible) [SeparableSpace (A.alg whole).space]
    (he : A.IsEvaluation τ r) (hr : r.IsDefect) (a : BicolouredNet.Adjunction r r')
    (ha : a.counit.IsDualizable) (hP0 : P.proj middle ≠ 0)
    (hinf : (∀ x : (P.summand.alg whole).Elements, ∃ c : ℂ, x = c • 1) ∨
      ∃ v : (P.summand.alg outerLeft).Elements, star v * v = 1 ∧ v * star v ≠ 1) :
    P.summand.muIndex ≠ ⊤ := by
  classical
  obtain ⟨e, hbij, hnat, hfirst, hsecond⟩ := he
  obtain ⟨π, hπn, hπc, hgen, hπM⟩ : ∃ π : (A.alg whole).Elements →⋆ₐ[ℂ]
      (a.counit.toBimodule.space →L[ℂ] a.counit.toBimodule.space),
      IsNormalMap (fun x => π x) ∧
      (∀ z, π (A.map middleIncl (e BiInterval.standard.leftPart z)) =
        a.counit.toBimodule.left (a.fusionFG.left _ z)) ∧
      generated (Set.range (fun x => π (A.map leftIncl x)) ∪
          Set.range fun y => π (A.map rightIncl y)) =
        a.counit.toBimodule.rightCommutant.commutant ∧
      ∀ x : (A.alg whole).Elements, (∀ y, Commute x (A.map middleIncl y)) →
        π x ∈ a.counit.toBimodule.leftCommutant :=
    exists_rep hA e hbij hnat hfirst hsecond a.fusionFG a.counit
  obtain ⟨Kd, Sd, Td, ⟨adj⟩⟩ := ha
  obtain ⟨E, C, hE, -, -, hC0, hC⟩ := adj.triangle.exists_expectation_rightImage
  set N' := a.counit.toBimodule.rightCommutant.commutant with hN'def
  set B := P.summand with hBdef
  have hB : B.IsConformal := P.isConformal_summand hA
  have hz := P.proj_mem_centreAlgebra whole
  have hp := P.isStarProjection_coe whole
  -- the central projection lives on the counit sector
  have hπp : π (P.proj whole) ≠ 0 := by
    obtain ⟨x, hx⟩ := (hbij BiInterval.standard.leftPart).2 (P.proj middle)
    intro h
    refine (a.counit_left_preimage_ne_zero hr (N := A.alg middle)
      (e BiInterval.standard.leftPart) (hbij _) (P.commute middle) hP0 hx).2 ?_
    rw [← P.map_proj middleIncl, ← hx, hπc] at h
    exact h
  -- the space of the summand
  have : SeparableSpace (B.alg whole).space :=
    IsSeparable.separableSpace (s := ((fixedSpace
      (P.proj whole : (A.alg whole).space →L[ℂ] (A.alg whole).space) :
        Submodule ℂ (A.alg whole).space) : Set (A.alg whole).space))
      (IsSeparable.of_separableSpace _)
  have : Nontrivial (B.alg whole).space := by
    obtain ⟨η, hη⟩ : ∃ η, (P.proj whole).1 η ≠ 0 := by
      by_contra h
      refine hπp ?_
      rw [show P.proj whole = 0 from Subtype.ext (ContinuousLinearMap.ext fun η => by
        simpa using not_exists.1 h η), _root_.map_zero]
    exact ⟨⟨⟨(P.proj whole).1 η, (mem_fixedSpace _).2 (by
      rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq])⟩, 0,
      fun h => hη (congrArg Subtype.val h)⟩⟩
  -- the two algebras
  set G₀ := Set.range (fun x => (B.map leftIncl x).1) ∪
    Set.range fun y => (B.map rightIncl y).1 with hG₀def
  set N := generated G₀ with hNdef
  set M := (generated (((B.alg whole).alg.commutant : Set _) ∪
    Set.range fun z => (B.map middleIncl z).1)).commutant with hMdef
  have hMiff : ∀ t, t ∈ M ↔ t ∈ (B.alg whole).alg ∧ ∀ z, Commute t (B.map middleIncl z).1 := by
    intro t
    rw [hMdef, mem_commutant_iff]
    refine ⟨fun h => ⟨?_, fun z => (h _ (subset_generated _ (Or.inr ⟨z, rfl⟩))).symm⟩,
      fun h g hg => ?_⟩
    · rw [← commutant_commutant (B.alg whole).alg, mem_commutant_iff]
      exact fun g hg => h g (subset_generated _ (Or.inl hg))
    · refine ((mem_ofCommutant.1 (generated_le ?_ hg) t rfl).1).symm
      rintro g (hg | ⟨z, rfl⟩)
      · refine mem_ofCommutant.2 ?_
        rintro _ rfl
        exact ⟨mem_commutant_iff.1 hg t h.1, mem_commutant_iff.1 hg _ (star_mem h.1)⟩
      · refine mem_ofCommutant.2 ?_
        rintro _ rfl
        refine ⟨(h.2 z).eq, ?_⟩
        have h2 := congrArg star (h.2 (star z)).eq
        rw [B.map_star, star_mul, star_mul] at h2
        simpa only [StarMemClass.coe_star, star_star] using h2.symm
  have hloc : ∀ {I : Interval} (f : Interval.Emb I whole),
      Disjoint (interior f.range) (interior middleIncl.range) →
        ∀ x, (B.map f x).1 ∈ M := fun {I} f hd x =>
    (hMiff _).2 ⟨(B.map f x).2, fun z => congrArg Subtype.val (hB.locality f middleIncl hd x z)⟩
  have hdl : Disjoint (interior leftIncl.range) (interior middleIncl.range) := by
    rw [show leftIncl.range = Icc outerLeft.lo outerLeft.hi from Interval.Emb.range_incl _ _,
      show middleIncl.range = Icc middle.lo middle.hi from Interval.Emb.range_incl _ _,
      interior_Icc, interior_Icc, middle_lo, middle_hi]
    exact Ioo_disjoint_Ioo.2 (by norm_num [outerLeft])
  have hdr : Disjoint (interior rightIncl.range) (interior middleIncl.range) := by
    rw [show rightIncl.range = Icc outerRight.lo outerRight.hi from Interval.Emb.range_incl _ _,
      show middleIncl.range = Icc middle.lo middle.hi from Interval.Emb.range_incl _ _,
      interior_Icc, interior_Icc, middle_lo, middle_hi]
    exact Ioo_disjoint_Ioo.2 (by norm_num [outerRight])
  have hNM : N ≤ M := by
    refine generated_le ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [hloc _ hdl x, hloc _ hdr x]
  have hscalar : ∀ t, t ∈ (B.alg whole).alg → (∀ x, Commute t (B.map leftIncl x).1) →
      (∀ x, Commute t (B.map middleIncl x).1) → (∀ x, Commute t (B.map rightIncl x).1) →
      ∃ c : ℂ, t = c • (1 : (B.alg whole).space →L[ℂ] (B.alg whole).space) :=
    fun t ht h₁ h₂ h₃ => isFactor_iff_isFactorB.1 (hirr whole) t ht <|
      mem_commutant_iff.2 fun g hg => ((hB.commute_of_commute_thirds leftIncl middleIncl rightIncl
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl middle_lo.symm middle_hi rfl
        h₁ h₂ h₃ ⟨g, hg⟩).eq).symm
  have hNf : N.IsFactorB := fun t ht ht' => hscalar t ((hMiff t).1 (hNM ht)).1
    (fun x => (mem_commutant_iff.1 ht' _ (subset_generated _ (Or.inl ⟨x, rfl⟩))).symm)
    ((hMiff t).1 (hNM ht)).2
    fun x => (mem_commutant_iff.1 ht' _ (subset_generated _ (Or.inr ⟨x, rfl⟩))).symm
  have hMf : M.IsFactorB := fun t ht ht' => hscalar t ((hMiff t).1 ht).1
    (fun x => (mem_commutant_iff.1 ht' _ (hloc _ hdl x)).symm) ((hMiff t).1 ht).2
    fun x => (mem_commutant_iff.1 ht' _ (hloc _ hdr x)).symm
  -- it is enough to find a normal expectation of finite index
  suffices h : ∃ F, Subfactor.IsExpectation N M F ∧ Subfactor.IsNormalOn M F ∧
      Subfactor.kosakiIndex N M F ≠ ⊤ by
    obtain ⟨F, hF, hFn, hfin⟩ := h
    exact hB.muIndex_ne_top_of_thirds hirr leftIncl middleIncl rightIncl (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) rfl middle_lo.symm middle_hi rfl
      (by rw [middle_lo, middle_hi]; norm_num [outerLeft])
      (by rw [middle_lo, middle_hi]; norm_num [outerRight]) hMiff hF hFn hfin
  rcases hinf with hsc | ⟨v, hv, hv'⟩
  · -- scalar algebras
    have hMN : M = N := le_antisymm (fun t ht => by
      obtain ⟨c, hc⟩ := hsc ⟨t, ((hMiff t).1 ht).1⟩
      rw [show t = c • (1 : (B.alg whole).space →L[ℂ] (B.alg whole).space) from
        congrArg Subtype.val hc]
      exact Subfactor.smul_mem_vonNeumann N _ (one_mem N)) hNM
    rw [hMN]
    have hid : Subfactor.IsExpectation N N id := ⟨le_rfl, fun _ hx => hx, fun _ _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ h => h, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨id, hid, fun s _ _ _ x hx => by rwa [Set.image_id], ?_⟩
    rw [Subfactor.kosakiIndex_eq_quasiBasisIndex hNf hNf hid,
      (Subfactor.quasiBasisIndex_eq_one_iff hid).2 rfl]
    exact ENNReal.one_ne_top
  -- the algebra of the outer thirds before the corner
  set GA := Set.range (fun x => (A.map leftIncl x).1) ∪
    Set.range fun y => (A.map rightIncl y).1 with hGAdef
  have hGA : GA ⊆ (A.alg whole).alg := by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [(A.map leftIncl x).2, (A.map rightIncl x).2]
  let ι : NormalStarAlgHom (generated GA) (A.alg whole).alg :=
    ⟨StarSubalgebra.inclusion fun _ hx => generated_le hGA hx,
      (NormalStarAlgHom.id (generated GA)).isNormal⟩
  let πN := π.comp ι.toStarAlgHom
  have hπN : IsNormalMap fun x => πN x := hπn.comp ι
  let qN := (cornerHom hz).comp ι.toStarAlgHom
  have hqN : IsNormalMap fun x => qN x := (isNormalMap_cornerMap hz).comp ι
  have hqval : ∀ x, qN x = (P.projection whole (ι x)).1 := fun x => rfl
  -- the generators in the two representations
  have hπGA : ∀ s ∈ GA, ∃ x : (generated GA).toStarSubalgebra, x.1 = s ∧ πN x ∈ N' := by
    intro s hs
    refine ⟨⟨s, subset_generated GA hs⟩, rfl, ?_⟩
    rw [← hgen]
    rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact subset_generated _ (Or.inl ⟨x, rfl⟩)
    · exact subset_generated _ (Or.inr ⟨x, rfl⟩)
  have hqGA : ∀ s ∈ GA, ∃ x : (generated GA).toStarSubalgebra, x.1 = s ∧ qN x ∈ N := by
    intro s hs
    refine ⟨⟨s, subset_generated GA hs⟩, rfl, subset_generated _ ?_⟩
    rw [hqval]
    rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨P.projection outerLeft x,
        congrArg Subtype.val (P.summand_map_projection leftIncl x)⟩
    · exact Or.inr ⟨P.projection outerRight x,
        congrArg Subtype.val (P.summand_map_projection rightIncl x)⟩
  have hN'range : N' ≤ IsNormalMap.range πN hπN := by
    rw [← hgen]
    refine generated_le ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨⟨_, subset_generated GA (Or.inl ⟨x, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨_, subset_generated GA (Or.inr ⟨x, rfl⟩)⟩, rfl⟩
  have hNrange : N ≤ IsNormalMap.range qN hqN := by
    refine generated_le ?_
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · obtain ⟨x, rfl⟩ := P.projection_surjective outerLeft y
      exact ⟨⟨_, subset_generated GA (Or.inl ⟨x, rfl⟩)⟩,
        (congrArg Subtype.val (P.summand_map_projection leftIncl x)).symm⟩
    · obtain ⟨x, rfl⟩ := P.projection_surjective outerRight y
      exact ⟨⟨_, subset_generated GA (Or.inr ⟨x, rfl⟩)⟩,
        (congrArg Subtype.val (P.summand_map_projection rightIncl x)).symm⟩
  have hp' : π (P.proj whole) ∈ N' := by
    rw [← P.map_proj leftIncl, ← hgen]
    exact subset_generated _ (Or.inl ⟨P.proj outerLeft, rfl⟩)
  -- the representation of the summand
  let j : M.toStarSubalgebra →⋆ₐ[ℂ] (B.alg whole).Elements :=
    StarSubalgebra.inclusion fun t ht => ((hMiff t).1 ht).1
  let σ : M.toStarSubalgebra →ₗ[ℂ]
      (a.counit.toBimodule.space →L[ℂ] a.counit.toBimodule.space) :=
    π.toAlgHom.toLinearMap ∘ₗ P.extend whole ∘ₗ j.toAlgHom.toLinearMap
  have hσproj : ∀ (t : M.toStarSubalgebra) (x : (A.alg whole).Elements),
      P.projection whole x = j t → σ t = π x * π (P.proj whole) := fun t x h => by
    show π (P.extend whole (j t)) = _
    rw [← h, P.extend_projection, _root_.map_mul]
  have hcomm : ∀ x, Commute (π x) (π (P.proj whole)) := fun x => ((P.commute whole x).map π).symm
  have hpp : π (P.proj whole) * π (P.proj whole) = π (P.proj whole) := by
    rw [← _root_.map_mul, (P.isStarProjection whole).isIdempotentElem.eq]
  have hps : star (π (P.proj whole)) = π (P.proj whole) := by
    rw [← StarHomClass.map_star, (P.isStarProjection whole).isSelfAdjoint.star_eq]
  have hσM : ∀ t : M.toStarSubalgebra, σ t ∈ a.counit.toBimodule.leftCommutant := by
    intro t
    obtain ⟨a', ha'⟩ := P.projection_surjective whole (j t)
    rw [hσproj t a' ha', ← _root_.map_mul]
    refine hπM _ fun y => ?_
    have h1 : j t * B.map middleIncl (P.projection middle y) =
        B.map middleIncl (P.projection middle y) * j t :=
      Subtype.ext (((hMiff t).1 t.2).2 (P.projection middle y)).eq
    rw [P.summand_map_projection, ← ha'] at h1
    have h2 := congrArg (P.extend whole) (((_root_.map_mul (P.projection whole) a'
      (A.map middleIncl y)).trans h1).trans (_root_.map_mul (P.projection whole) _ a').symm)
    rw [P.extend_projection, P.extend_projection] at h2
    show _ = _
    rw [mul_assoc, (P.commute whole _).eq, ← mul_assoc, h2, mul_assoc]
  refine Subfactor.exists_finite_index_expectation_of_rep hNf hMf hNM
    (v := (B.map leftIncl v).1) (subset_generated _ (Or.inl ⟨v, rfl⟩)) ?_ ?_ σ
    ((hπn.comp_map (isNormalMap_cornerExtend hz hp)).comp_map (isNormalMap_subtype M))
    (fun x y => ?_) (fun x => ?_) ?_ hE hC0.le hC (fun t => ?_) (fun t ht => ?_) fun t => ?_
  · have h : star (B.map leftIncl v) * B.map leftIncl v = 1 := by
      rw [← B.map_star, ← B.map_mul leftIncl (Interval.Emb.isPreserving_incl _ _), hv, B.map_one]
    exact congrArg Subtype.val h
  · intro h
    refine hv' (B.map_injective leftIncl ?_)
    rw [B.map_mul leftIncl (Interval.Emb.isPreserving_incl _ _), B.map_star, B.map_one]
    exact Subtype.ext h
  · obtain ⟨a', ha'⟩ := P.projection_surjective whole (j x)
    obtain ⟨b', hb'⟩ := P.projection_surjective whole (j y)
    rw [hσproj x a' ha', hσproj y b' hb', hσproj (x * y) (a' * b')
      (((_root_.map_mul (P.projection whole) a' b').trans (congrArg₂ (· * ·) ha' hb')).trans
        (_root_.map_mul j x y).symm), _root_.map_mul,
      mul_assoc (π a') (π (P.proj whole)), ← mul_assoc (π (P.proj whole)) (π b'),
      ← (hcomm b').eq, mul_assoc (π b'), hpp, mul_assoc]
  · obtain ⟨a', ha'⟩ := P.projection_surjective whole (j x)
    rw [hσproj x a' ha', hσproj (star x) (star a')
      (((StarHomClass.map_star (P.projection whole) a').trans (congrArg star ha')).trans
        (StarHomClass.map_star j x).symm), star_mul, hps, ← StarHomClass.map_star π a']
    exact (hcomm (star a')).eq
  · rw [hσproj 1 1 ((_root_.map_one (P.projection whole)).trans (_root_.map_one j).symm),
      _root_.map_one, one_mul]
    exact hπp
  · exact hσM t
  · obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 (hNrange ht)
    rw [hσproj t (ι x) (Subtype.ext hx)]
    exact mul_mem (IsNormalMap.apply_mem_of_generators le_rfl πN hπN N' hπGA x) hp'
  · obtain ⟨a', ha'⟩ := P.projection_surjective whole (j t)
    obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 (hN'range (hE.map_mem (hσM t)))
    have hu := IsNormalMap.apply_mem_of_generators le_rfl qN hqN N hqGA x
    let u : M.toStarSubalgebra := ⟨qN x, hNM hu⟩
    refine ⟨u, hu, ?_⟩
    rw [hσproj u (ι x) (Subtype.ext rfl)]
    have h3 := hE.map_mul_mul (one_mem N') (hσM t) hp'
    rw [one_mul, one_mul] at h3
    have h4 : σ t * π (P.proj whole) = σ t := by rw [hσproj t a' ha', mul_assoc, hpp]
    rw [h4] at h3
    rw [h3, ← hx]
    rfl

end CentralFamily

end Net

end ConformalNet
