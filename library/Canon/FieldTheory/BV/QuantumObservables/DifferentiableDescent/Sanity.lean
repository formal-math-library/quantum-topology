/-
Tests for Weiss descent in differentiable cochain complexes.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.FieldTheory.BV.QuantumObservables.DifferentiableDescent
import Canon.FieldTheory.Prefactorization.Sanity
import Canon.FieldTheory.WeissDescent.Completed.Sanity
import Canon.Lemmas.Analysis.SpecialCurve
import Canon.Lemmas.FurtherNotions.CompletedDescent.ConstantSmooth
import Canon.Lemmas.FurtherNotions.CompletedDescent.DifferentiableValues
import Canon.Lemmas.FurtherNotions.CompletedDescent.FiltrationExamples
import Canon.Lemmas.FurtherNotions.CompletedDescent.SequenceForms
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothLimits
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Sanity checks for descent in differentiable complexes

Maps from a point give back descent with completed direct sums.  If every value has its finest
structure, in which all linear forms are bounded, there is no difference: for plain direct sums the
two conditions are equivalent, and so the constant algebra of real numbers satisfies both.  With a
coarser structure on the whole space there is one: the constant algebra of sequences satisfies
descent, but a curve of sequences that is smooth under the coordinates need not have a smooth lift
to the cover by finite sets.

Limits of smooth maps are smooth for a complete filtration by convenient vector spaces exactly when
each linear form vanishes on a step.
-/

namespace FurtherNotions.PrefactorizationAlgebra.DifferentiableDescentTests

open TopologicalSpace CompletedDescentTests
open scoped ContDiff Manifold Topology

universe u v w

section Points

variable {R : Type u} [CommRing R] [Algebra ℝ R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)}
  {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- A quasi-isomorphism on the maps from a point is a quasi-isomorphism. -/
theorem isQuasiIsoOn_of_const {P A B : Type*} [Unique P] [AddCommGroup A] [AddCommGroup B]
    {C : ℤ → Set A} {D : ℤ → Set B} {dC : ℤ → A → A} {dD : ℤ → B → B} {f : A → B}
    {C' : ℤ → Set (P → A)} {D' : ℤ → Set (P → B)} (hC : ∀ m c, (fun _ => c) ∈ C' m ↔ c ∈ C m)
    (hD : ∀ m b, (fun _ => b) ∈ D' m ↔ b ∈ D m)
    (h : IsQuasiIsoOn C' (fun m c t => dC m (c t)) D' (fun m b t => dD m (b t))
      fun c t => f (c t)) : IsQuasiIsoOn C dC D dD f where
  source :=
    { zero_mem := fun m => (hC m 0).1 (h.source.zero_mem m)
      sub_mem := fun m a ha b hb => (hC m _).1 (h.source.sub_mem m _ ((hC m a).2 ha) _
        ((hC m b).2 hb))
      d_mem := fun m a ha => (hC _ _).1 (h.source.d_mem m _ ((hC m a).2 ha))
      d_sub := fun m a ha b hb => congrFun (h.source.d_sub m _ ((hC m a).2 ha) _
        ((hC m b).2 hb)) default
      d_d := fun m a ha => congrFun (h.source.d_d m _ ((hC m a).2 ha)) default }
  target :=
    { zero_mem := fun m => (hD m 0).1 (h.target.zero_mem m)
      sub_mem := fun m a ha b hb => (hD m _).1 (h.target.sub_mem m _ ((hD m a).2 ha) _
        ((hD m b).2 hb))
      d_mem := fun m a ha => (hD _ _).1 (h.target.d_mem m _ ((hD m a).2 ha))
      d_sub := fun m a ha b hb => congrFun (h.target.d_sub m _ ((hD m a).2 ha) _
        ((hD m b).2 hb)) default
      d_d := fun m a ha => congrFun (h.target.d_d m _ ((hD m a).2 ha)) default }
  map_mem m c hc := (hD m _).1 (h.map_mem m _ ((hC m c).2 hc))
  map_sub m a ha b hb := congrFun (h.map_sub m _ ((hC m a).2 ha) _ ((hC m b).2 hb)) default
  map_d m c hc := congrFun (h.map_d m _ ((hC m c).2 hc)) default
  exists_cocycle m x hx hdx := by
    obtain ⟨c, hc, hdc, y, hy, e⟩ := h.exists_cocycle m _ ((hD m x).2 hx) (funext fun _ => hdx)
    exact ⟨c default, (hC m _).1 (eq_const_of_unique c ▸ hc), congrFun hdc default, y default,
      (hD _ _).1 (eq_const_of_unique y ▸ hy), congrFun e default⟩
  exists_primitive m c hc hdc y hy e := by
    obtain ⟨b, hb, hdb⟩ := h.exists_primitive m _ ((hC m c).2 hc) (funext fun _ => hdc) _
      ((hD _ y).2 hy) (funext fun _ => e)
    exact ⟨b default, (hC _ _).1 (eq_const_of_unique b ▸ hb), congrFun hdb default⟩

/-- **Descent on points.**  Descent in differentiable complexes contains descent with completed
direct sums, by the maps from a point. -/
theorem satisfiesCompletedWeissDescent (h : SatisfiesDifferentiableWeissDescent F S probe) :
    SatisfiesCompletedWeissDescent F S := by
  let := Unique.mk' (EuclideanSpace ℝ (Fin 0))
  refine ⟨h.1.2.1, fun U ι V hV k => isQuasiIsoOn_of_const (fun m c => ?_) (fun m b => ?_)
    (h.2 0 (EuclideanSpace ℝ (Fin 0)) U ι V hV k)⟩
  · refine and_congr ⟨fun h => ⟨h.1 default, fun k => ?_⟩, fun h => ⟨fun _ => h.1, fun k t =>
      ⟨Set.univ, Filter.univ_mem, (h.2 k).subset ?_⟩, fun _ _ _ _ _ => contMDiff_const⟩⟩
      ⟨fun h => h default, fun h _ => h⟩
    · obtain ⟨W, hW, hfin⟩ := h.2.1 k default
      exact hfin.subset fun σ hσ => ⟨default, mem_of_mem_nhds hW, hσ⟩
    · rintro σ ⟨_, -, hσ⟩
      exact hσ
  · exact ⟨fun h => ⟨h.1 default, h.2.2 default⟩, fun h =>
      ⟨fun _ => h.1, fun _ _ _ => contMDiff_const, fun _ => h.2⟩⟩

end Points

section Products

variable {R : Type u} [CommRing R] [Algebra ℝ R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- The products of two opens are smooth. -/
theorem isScalarlyBounded_mul (h : HasDifferentiableValues F probe) {U V W : Opens X} (hU : U ≤ W)
    (hV : V ≤ W) (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) (A : Set ((F.obj U).X p))
    (B : Set ((F.obj V).X q)) (hA : IsScalarlyBounded (fun φ : probe U p => φ.1) A)
    (hB : IsScalarlyBounded (fun φ : probe V q => φ.1) B) :
    IsScalarlyBounded (fun φ : probe W r => φ.1)
      (Set.image2 (fun a b => F.mul hU hV hd hr a b) A B) := by
  have hp : Pairwise fun i j => Disjoint (![U, V] i) (![U, V] j) := by
    simpa [Pairwise, Fin.forall_fin_two] using ⟨hd, hd.symm⟩
  have hr' : ∑ i, ![p, q] i = r := (Fin.sum_univ_two _).trans hr
  refine fun φ => (h.2.2.2 (Fin.forall_fin_two.2 ⟨hU, hV⟩) hp hr'
    (Fin.cons A (Fin.cons B fun i => i.elim0)) (Fin.forall_fin_two.2 ⟨hA, hB⟩) φ).imp fun C hC => ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hC _ ⟨Fin.cons a (Fin.cons b fun i => i.elim0),
    Fin.forall_fin_two.2 ⟨fun _ => ha, fun _ => hb⟩,
    PrefactorizationAlgebra.Sanity.prod_pair F _ hp hr' hr _⟩

/-- **Over formal series** the prefactorization algebras in differentiable cochain complexes are the
ones whose values are differentiable modules over the series. -/
theorem isDifferentiable_iff {F : PrefactorizationAlgebra.{v} (PowerSeries ℝ) X}
    {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)} : IsDifferentiable F probe ↔
      HasDifferentiableValues F probe ∧ ∀ (U : Opens X) (p : ℤ),
        letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
        BVTheory.IsDifferentiableSeriesModule (fun φ : probe U p => φ.1) Set.univ :=
  ⟨fun h => ⟨hasDifferentiableValues_of_mul (fun U p =>
      @BVTheory.IsDifferentiableSeriesModule.toIsConvenientOn _ _ _ (_) (_) _ _
        (h.isDifferentiableSeriesModule U p)) h.isScalarlyBoundedMap_d h.isScalarlyBounded_mul,
    h.isDifferentiableSeriesModule⟩, fun h => ⟨h.2, h.1.2.1, h.1.2.2.1, isScalarlyBounded_mul h.1⟩⟩

/-- With the filtration that ends after one step they are algebras in pro-cochain complexes. -/
theorem isDifferentiableFiltration_plain (h : HasDifferentiableValues F probe) :
    IsDifferentiableFiltration F (plainFiltration F) probe :=
  ⟨isCompleteFiltration_plain F, fun k U p =>
    ⟨@isConvenientOn_plainFiltration _ _ _ _ _ _ _ (_) _ _ (h.1 U p) k, fun _ hU _ =>
      extend_mem (isCompleteFiltration_plain F) hU⟩,
    fun _ _ _ _ _ _ _ _ _ b hb hbS => ⟨b 1, hb 1, fun k t =>
      sub_mem_plainFiltration (b := (b · t)) (hbS · t) k⟩⟩

end Products

section Filtrations

variable {R : Type u} [CommRing R] [Algebra ℝ R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)}
  {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- **Limits of smooth maps are smooth** for a complete filtration by convenient vector spaces
exactly when each linear form vanishes on a step. -/
theorem isDifferentiableFiltration_iff (hS : IsCompleteFiltration F S)
    (h : ∀ (k : ℕ) (U : Opens X) (p : ℤ),
      letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
      IsConvenientOn (fun φ : probe U p => φ.1) (S k U p)) :
    IsDifferentiableFiltration F S probe ↔
      ∀ (U : Opens X) (p : ℤ), ∀ φ ∈ probe U p, ∃ k, ∀ a ∈ S k U p, φ a = 0 := by
  refine ⟨fun hF U p φ hφ => ?_, isDifferentiableFiltration_of_forms hS h⟩
  let := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  have h0 (a : (F.obj U).X p) : a ∈ S 0 U p := (hS.zero U p).ge trivial
  exact SmoothLimits.exists_forall_eq_zero_of_exists_limit
    (fun ψ hψ x y => (h 0 U p).map_add ⟨ψ, hψ⟩ x (h0 x) y (h0 y))
    (fun ψ hψ r x => (h 0 U p).map_smul ⟨ψ, hψ⟩ r x (h0 x))
    (antitone_nat_of_succ_le fun k => hS.succ_subset k U p)
    (fun k r x hx => (h k U p).smul_mem r x hx) (fun x => hS.eq_zero U p x)
    (fun b => hF.2.2 1 _ U p b) hφ

open SequenceAlgebra in
/-- **Steps that are not closed.**  The constant algebra of numbers and sequences is complete for
the filtration by the finite sequences, but these are no convenient vector space under the
coordinates. -/
theorem not_isDifferentiableFiltration_finiteSequences :
    ¬IsDifferentiableFiltration (algebra ℕ 0 0) (twoStep (finiteSequences ℕ))
      fun _ => coordinates :=
  fun h => not_isConvenientOn_finiteSequences ⊤ (h.2.1 1 ⊤ 0).1

/-- **Limits that are not smooth.**  The constant algebra of formal power series is complete for
their order, but with all linear forms it is not the limit of its quotients, as a form can be one on
all powers of the variable. -/
theorem not_isDifferentiableFiltration_powerSeries :
    ¬IsDifferentiableFiltration (ringData ℕ (PowerSeries ℝ)).algebra
      (ringFiltration ℕ fun k => {f | PowerSeries.X ^ k ∣ f}) fun U p =>
        Set.range fun (l : ((ringData ℕ (PowerSeries ℝ)).algebra.obj U).X p →ₗ[ℝ] ℝ) a => l a := by
  intro h
  obtain ⟨l, hl⟩ := exists_linearMap_X_pow
  obtain ⟨k, hk⟩ := (isDifferentiableFiltration_iff h.1 fun k U p => (h.2.1 k U p).1).1 h ⊤ 0 _
    ⟨l.comp ((ringData ℕ (PowerSeries ℝ)).S ⊤ 0).subtype, rfl⟩
  exact one_ne_zero ((hl k).symm.trans (hk (ringElement ⊤ (PowerSeries.X ^ k)) (dvd_refl _)))

end Filtrations

section Constant

variable {A : Type} [CommRing A] [Algebra ℝ A] {κ : Type*} {φ : κ → A → ℝ}

/-- **Constant algebras.**  With linear forms on a commutative real algebra its constant algebra
satisfies descent in differentiable complexes exactly when they make it a convenient vector space
with a smooth product. -/
theorem satisfiesDifferentiableWeissDescent_ring_iff :
    SatisfiesDifferentiableWeissDescent (ringData ℕ A).algebra
        (plainFiltration (ringData ℕ A).algebra) (ConstantRing.forms φ) ↔
      IsConvenientOn φ Set.univ ∧ ∀ B B', IsScalarlyBounded φ B → IsScalarlyBounded φ B' →
        IsScalarlyBounded φ (Set.image2 (· * ·) B B') := by
  constructor
  · intro h
    have hB {U : Opens ℕ} {B : Set A} (hB : IsScalarlyBounded φ B) :
        IsScalarlyBounded (fun ψ : ConstantRing.forms φ U 0 => ψ.1) (ringElement U '' B) := by
      rw [ConstantRing.isScalarlyBounded_forms, Set.image_image]
      exact (Set.image_id B).symm ▸ hB
    refine ⟨SequenceForms.isConvenientOn_congr (Set.Subset.antisymm ?_ ?_)
      (@IsConvenientOn.of_identification A _ _ _ (ringElement ⊤) _ _ _ _ (_) _ (h.1.1.1 ⊤ 0)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ h => congrArg Subtype.val h)
        (Set.range_eq_univ.2 fun a => ⟨a.1, rfl⟩) rfl), fun B B' h1 h2 => ?_⟩
    · rintro _ ⟨⟨_, ⟨_, i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, ⟨_, i, rfl⟩, rfl⟩, rfl⟩
    · have h3 := isScalarlyBounded_mul h.1.1 (bot_le (a := ⊥)) le_rfl disjoint_bot_left
        (zero_add 0) _ _ (hB h1) (hB h2)
      rw [ConstantRing.isScalarlyBounded_mul_forms, Set.image_image, Set.image_image] at h3
      refine fun i => (h3 i).imp fun C hC => ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hC _ ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨h, hmul⟩
    have hP := hasDifferentiableValues_of_mul (ConstantRing.isConvenientOn_forms h)
      ConstantRing.isScalarlyBoundedMap_d fun {U V W} hU hV hd {p q r} hr B B' hB hB' =>
        (ConstantRing.isScalarlyBounded_mul_forms hU hV hd hr B B').2 (hmul _ _
          (ConstantRing.isScalarlyBounded_forms.1 hB) (ConstantRing.isScalarlyBounded_forms.1 hB'))
    exact ⟨⟨hP, isDifferentiableFiltration_plain hP⟩, fun d N _ _ _ _ _ U ι V hV k =>
      ConstantRing.isQuasiIsoOn_smooth h hV k⟩

end Constant

section Forms

variable {A B E : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup E] [Module ℝ E] {d : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]

/-- A linear map has a linear section over each subspace of its image. -/
theorem exists_section {K : Submodule ℝ E} {G : E →ₗ[ℝ] B} {W : Submodule ℝ B}
    (h : W ≤ K.map G) : ∃ s : B →ₗ[ℝ] E, ∀ w ∈ W, s w ∈ K ∧ G (s w) = w := by
  obtain ⟨g, hg⟩ := (G.submoduleMap K).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (G.submoduleMap_surjective K))
  obtain ⟨s, hs⟩ := LinearMap.exists_extend (K.subtype.comp (g.comp (Submodule.inclusion h)))
  refine ⟨s, fun w hw => ?_⟩
  have h1 : s w = (g ⟨w, h hw⟩ : E) := LinearMap.congr_fun hs ⟨w, hw⟩
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨w, h hw⟩)
  exact h1 ▸ ⟨(g _).2, h2⟩

/-- A map that is linear on a subspace extends to a linear map. -/
theorem exists_linearMap {K : Submodule ℝ A} {g : A → B}
    (hsub : ∀ a ∈ K, ∀ b ∈ K, g (a - b) = g a - g b) (hsmul : ∀ r : ℝ, ∀ a, g (r • a) = r • g a) :
    ∃ L : A →ₗ[ℝ] B, ∀ a ∈ K, L a = g a := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    ({ toFun := fun a => g a
       map_add' := fun a b => by
        have h := hsub a a.2 ((-1 : ℝ) • b) (K.smul_mem _ b.2)
        rw [hsmul] at h
        simpa using h
       map_smul' := fun r a => hsmul r a } : K →ₗ[ℝ] B)
  exact ⟨L, fun a ha => LinearMap.congr_fun hL ⟨a, ha⟩⟩

variable (d) in
/-- **A quasi-isomorphism of complexes of vector spaces is one on smooth maps**, for the maps that
are smooth under all linear forms. -/
theorem isQuasiIsoOn_smoothMaps {C : ℤ → Submodule ℝ A} {D : ℤ → Submodule ℝ B} {dC : ℤ → A → A}
    {dD : ℤ → B → B} {f : A → B}
    (h : IsQuasiIsoOn (fun m => (C m : Set A)) dC (fun m => (D m : Set B)) dD f)
    (hC : ∀ m (r : ℝ) a, dC m (r • a) = r • dC m a) (hD : ∀ m (r : ℝ) a, dD m (r • a) = r • dD m a)
    (hf : ∀ (r : ℝ) a, f (r • a) = r • f a) :
    IsQuasiIsoOn
      (fun m => {c : N → A | (∀ t, c t ∈ C m) ∧
        ∀ l : A →ₗ[ℝ] ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => l (c t)})
      (fun m c t => dC m (c t))
      (fun m => {b : N → B | (∀ t, b t ∈ D m) ∧
        ∀ l : B →ₗ[ℝ] ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => l (b t)})
      (fun m b t => dD m (b t)) fun c t => f (c t) := by
  choose L hL using fun m => exists_linearMap (h.source.d_sub m) (hC m)
  choose M hM using fun m => exists_linearMap (h.target.d_sub m) (hD m)
  choose P hP using fun m => exists_linearMap (h.map_sub m) hf
  refine
    { source :=
      { zero_mem := fun m => ⟨fun _ => zero_mem _, fun l => by simpa using contMDiff_const⟩
        sub_mem := fun m a ha b hb => ⟨fun t => sub_mem (ha.1 t) (hb.1 t), fun l => by
          simpa only [Pi.sub_apply, map_sub] using (ha.2 l).sub (hb.2 l)⟩
        d_mem := fun m a ha => ⟨fun t => h.source.d_mem m _ (ha.1 t), fun l => by
          simpa [hL m _ (ha.1 _)] using ha.2 (l.comp (L m))⟩
        d_sub := fun m a ha b hb => funext fun t => h.source.d_sub m _ (ha.1 t) _ (hb.1 t)
        d_d := fun m a ha => funext fun t => h.source.d_d m _ (ha.1 t) }
      target :=
      { zero_mem := fun m => ⟨fun _ => zero_mem _, fun l => by simpa using contMDiff_const⟩
        sub_mem := fun m a ha b hb => ⟨fun t => sub_mem (ha.1 t) (hb.1 t), fun l => by
          simpa only [Pi.sub_apply, map_sub] using (ha.2 l).sub (hb.2 l)⟩
        d_mem := fun m a ha => ⟨fun t => h.target.d_mem m _ (ha.1 t), fun l => by
          simpa [hM m _ (ha.1 _)] using ha.2 (l.comp (M m))⟩
        d_sub := fun m a ha b hb => funext fun t => h.target.d_sub m _ (ha.1 t) _ (hb.1 t)
        d_d := fun m a ha => funext fun t => h.target.d_d m _ (ha.1 t) }
      map_mem := fun m c hc => ⟨fun t => h.map_mem m _ (hc.1 t), fun l => by
        simpa [hP m _ (hc.1 _)] using hc.2 (l.comp (P m))⟩
      map_sub := fun m a ha b hb => funext fun t => h.map_sub m _ (ha.1 t) _ (hb.1 t)
      map_d := fun m c hc => funext fun t => h.map_d m _ (hc.1 t)
      exists_cocycle := fun m x hx hdx => ?_
      exists_primitive := fun m c hc hdc y hy e => ?_ }
  · obtain ⟨s, hs⟩ := exists_section (K := (C m ⊓ LinearMap.ker (L m)).prod (D (m - 1)))
      (G := (P m).coprod (-M (m - 1))) (W := D m ⊓ LinearMap.ker (M m)) fun w hw => by
        obtain ⟨c, hc, hdc, y, hy, e⟩ := h.exists_cocycle m w hw.1 ((hM m w hw.1).symm.trans hw.2)
        exact ⟨(c, y), ⟨⟨hc, (hL m c hc).trans hdc⟩, hy⟩, by
          rw [LinearMap.coprod_apply, hP m c hc, LinearMap.neg_apply, hM _ y hy, ← e]
          abel⟩
    have hs' (t : N) := hs (x t) ⟨hx.1 t, (hM m _ (hx.1 t)).trans (congrFun hdx t)⟩
    refine ⟨fun t => (s (x t)).1, ⟨fun t => (hs' t).1.1.1, fun l =>
      hx.2 (l.comp ((LinearMap.fst ℝ A B).comp s))⟩,
      funext fun t => (hL m _ (hs' t).1.1.1).symm.trans (hs' t).1.1.2,
      fun t => (s (x t)).2, ⟨fun t => (hs' t).1.2, fun l =>
      hx.2 (l.comp ((LinearMap.snd ℝ A B).comp s))⟩, funext fun t => ?_⟩
    have h1 := (hs' t).2
    rw [LinearMap.coprod_apply, hP m _ (hs' t).1.1.1, LinearMap.neg_apply, hM _ _ (hs' t).1.2,
      ← sub_eq_add_neg, sub_eq_iff_eq_add] at h1
    exact sub_eq_iff_eq_add'.2 h1
  · obtain ⟨s, hs⟩ := exists_section (K := C (m - 1)) (G := L (m - 1))
      (W := (C (m - 1)).map (L (m - 1))) le_rfl
    have hs' (t : N) := hs (c t) (by
      obtain ⟨b, hb, e⟩ := h.exists_primitive m _ (hc.1 t) (congrFun hdc t) _ (hy.1 t)
        (congrFun e t)
      exact ⟨b, hb, (hL _ b hb).trans e⟩)
    exact ⟨fun t => s (c t), ⟨fun t => (hs' t).1, fun l => hc.2 (l.comp s)⟩,
      funext fun t => (hL _ _ (hs' t).1).symm.trans (hs' t).2⟩

/-- A linear map that is injective on a subspace has a linear inverse there. -/
theorem exists_inverse {K : Submodule ℝ A} {ρ : A →ₗ[ℝ] B} (h : ∀ a ∈ K, ρ a = 0 → a = 0) :
    ∃ g : B →ₗ[ℝ] A, ∀ a ∈ K, g (ρ a) = a := by
  obtain ⟨g, hg⟩ := (ρ.domRestrict K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a ha => Subtype.ext (h a a.2 ha))
  exact ⟨K.subtype.comp g, fun a ha => congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, ha⟩)⟩

/-- A map to a finite product is smooth under all linear forms if its components are. -/
theorem contMDiff_pi {κ : Type*} [Finite κ] {M : κ → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℝ (M i)] {c : N → ∀ i, M i}
    (h : ∀ i (l : M i →ₗ[ℝ] ℝ), ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => l (c t i))
    (l : (∀ i, M i) →ₗ[ℝ] ℝ) : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => l (c t) := by
  classical
  have := Fintype.ofFinite κ
  have e (t : N) : l (c t) = ∑ i, l.comp (LinearMap.single ℝ M i) (c t i) := by
    conv_lhs => rw [← Finset.univ_sum_single (c t), map_sum]
    rfl
  simp only [e]
  exact contMDiff_finsetSum fun i _ => h i _

end Forms

section Finest

variable {X : Type w} [TopologicalSpace X] (F : PrefactorizationAlgebra.{v} ℝ X)

/-- All linear forms on the values. -/
def allForms (U : Opens X) (p : ℤ) : Set ((F.obj U).X p → ℝ) :=
  Set.range fun (l : (F.obj U).X p →ₗ[ℝ] ℝ) a => l a

variable {F}

theorem isScalarlyBounded_allForms_iff {U : Opens X} {p : ℤ} {A : Set ((F.obj U).X p)} :
    IsScalarlyBounded (fun φ : allForms F U p => φ.1) A ↔
      IsScalarlyBounded (fun (l : (F.obj U).X p →ₗ[ℝ] ℝ) a => l a) A :=
  ⟨fun h l => h ⟨_, l, rfl⟩, fun h φ => by
    obtain ⟨_, l, rfl⟩ := φ
    exact h l⟩

/-- All values are differentiable complexes with all their linear forms. -/
theorem hasDifferentiableValues_allForms : HasDifferentiableValues F (allForms F) := by
  refine hasDifferentiableValues_of_mul (fun U p => ?_) (fun U p B _ hB => ?_)
    fun {U V W} hU hV h {p q r} hr A B hA hB => ?_
  · have h : IsConvenientOn (fun φ : allForms F U p => φ.1) Set.univ :=
      SequenceForms.isConvenientOn_congr (Subtype.range_coe (s := allForms F U p)).symm
        ConvenientAllForms.isConvenientOn_univ
    exact h
  · rintro ⟨_, l, rfl⟩
    obtain ⟨C, hC⟩ := hB ⟨_, l.comp ((F.obj U).d p (p + 1)).hom, rfl⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hC x hx
  · rw [isScalarlyBounded_allForms_iff] at hA hB ⊢
    exact ConvenientAllForms.isScalarlyBounded_image2 (F.mul hU hV h hr) hA hB

variable {ι : Type w} {V : ι → Opens X} {d : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]

/-- The finite families of degree `m`. -/
def cochains (F : PrefactorizationAlgebra.{v} ℝ X) (V : ι → Opens X) (m : ℤ) :
    Submodule ℝ (CechFamily F V) where
  carrier := {c | IsCompletedCechCochain F (plainFiltration F) V m c}
  add_mem' {a b} ha hb := by
    refine ⟨fun p i q hq => ?_, fun k => ((ha.2 k).union (hb.2 k)).subset fun σ hσ => ?_⟩
    · change a p i q + b p i q = 0
      rw [ha.1 p i q hq, hb.1 p i q hq, add_zero]
    · by_contra h
      rw [Set.mem_union, not_or] at h
      obtain h1 | h1 := not_not.1 h.1
      · exact hσ (Or.inl h1)
      · obtain h2 | h2 := not_not.1 h.2
        · exact hσ (Or.inl h2)
        · refine hσ (Or.inr ?_)
          change a σ.1 σ.2 _ + b σ.1 σ.2 _ = 0
          rw [h1, h2, add_zero]
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun k => Set.finite_empty.subset fun σ hσ => hσ (Or.inr rfl)⟩
  smul_mem' r a ha := by
    refine ⟨fun p i q hq => ?_, fun k => (ha.2 k).subset fun σ hσ h => hσ (h.imp_right fun h => ?_)⟩
    · change r • a p i q = 0
      rw [ha.1 p i q hq, smul_zero]
    · change r • a σ.1 σ.2 _ = 0
      rw [h, smul_zero]

/-- The component on the intersection of some members. -/
def component (σ : Σ p : ℕ, Fin (p + 1) → ι) (q : ℤ) :
    CechFamily F V →ₗ[ℝ] (F.obj (⨅ j, V (σ.2 j))).X q where
  toFun c := c σ.1 σ.2 q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For all linear forms and plain direct sums the smooth maps to the Čech complex are those that
are smooth under all its linear forms. -/
theorem isSmoothCechFamily_iff {m : ℤ} {c : N → CechFamily F V} :
    IsSmoothCechFamily F (plainFiltration F) (allForms F) V d m c ↔ (∀ t, c t ∈ cochains F V m) ∧
      ∀ l : CechFamily F V →ₗ[ℝ] ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => l (c t) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hc (t : N) : c t ∈ cochains F V m := ⟨h1 t, fun k => by
      obtain ⟨W, hW, hfin⟩ := h2 k t
      exact hfin.subset fun σ hσ => ⟨t, mem_of_mem_nhds hW, hσ⟩⟩
    refine ⟨hc, fun l t₀ => ?_⟩
    obtain ⟨W, hW, hfin⟩ := h2 1 t₀
    let T : Set (Σ p : ℕ, Fin (p + 1) → ι) :=
      {σ | ∃ t ∈ W, c t σ.1 σ.2 (m + σ.1) ∉ plainFiltration F 1 _ _}
    have : Finite T := hfin.to_subtype
    -- near the point the map is determined by its components on finitely many intersections
    obtain ⟨g, hg⟩ := exists_inverse
      (K := cochains F V m ⊓ ⨅ σ : ↥Tᶜ, LinearMap.ker (component σ.1 (m + σ.1.1)))
      (ρ := LinearMap.pi fun σ : T => component σ.1 (m + σ.1.1)) fun a ha h0 => by
        funext p i q
        obtain rfl | hq := eq_or_ne q (m + p)
        · by_cases hσ : ⟨p, i⟩ ∈ T
          · exact congrFun h0 ⟨_, hσ⟩
          · exact (Submodule.mem_iInf _).1 ha.2 ⟨_, hσ⟩
        · exact ha.1.1 p i q hq
    refine (contMDiff_pi (c := fun t (σ : T) => component σ.1 (m + σ.1.1) (c t))
      (fun σ l => h3 _ _ _ _ ⟨l, rfl⟩) (l.comp g) t₀).congr_of_eventuallyEq
        (Filter.mem_of_superset hW fun t ht => ?_)
    refine congrArg l (hg (c t) ⟨hc t, (Submodule.mem_iInf _).2 fun σ => ?_⟩).symm
    by_contra h
    exact σ.2 ⟨t, ht, fun h' => h (h'.resolve_left one_ne_zero)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => (h1 t).1, fun k t₀ => ?_, fun p i q φ ⟨l, hl⟩ => hl ▸
      h2 (l.comp (component ⟨p, i⟩ q))⟩
    have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
    obtain ⟨W, hW, hWt⟩ := exists_compact_mem_nhds t₀
    refine ⟨W, hWt, ?_⟩
    have hb : IsScalarlyBounded (fun (l : CechFamily F V →ₗ[ℝ] ℝ) a => l a) (c '' W) := fun l => by
      obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn (h2 l).continuous.continuousOn
      exact ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hC t ht⟩
    have := ConvenientAllForms.finiteDimensional_span hb
    obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 this
    have hle : Submodule.span ℝ (s : Set (CechFamily F V)) ≤ cochains F V m :=
      hs.trans_le (Submodule.span_le.2 (by rintro _ ⟨t, -, rfl⟩; exact h1 t))
    refine (s.finite_toSet.biUnion fun a ha => (hle (Submodule.subset_span ha)).2 k).subset ?_
    rintro σ ⟨t, htW, ht⟩
    by_contra h
    simp only [Set.mem_iUnion, not_exists] at h
    have hk : k ≠ 0 := fun hk => ht (Or.inl hk)
    have h3 : Submodule.span ℝ (s : Set (CechFamily F V)) ≤ LinearMap.ker (component σ (m + σ.1)) :=
      Submodule.span_le.2 fun a ha => (not_not.1 (h a ha)).resolve_left hk
    exact ht (Or.inr (h3 (hs.ge (Submodule.subset_span ⟨t, htW, rfl⟩))))

/-- The elements of degree `m`. -/
def elements (F : PrefactorizationAlgebra.{v} ℝ X) (U : Opens X) (m : ℤ) :
    Submodule ℝ (∀ q, (F.obj U).X q) where
  carrier := {b | ∀ q, q ≠ m → b q = 0}
  add_mem' {a b} ha hb q hq := by rw [Pi.add_apply, ha q hq, hb q hq, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r a ha q hq := by rw [Pi.smul_apply, ha q hq, smul_zero]

theorem isSmoothFamily_iff {U : Opens X} {m : ℤ} {b : N → ∀ q, (F.obj U).X q} :
    ((∀ t q, q ≠ m → b t q = 0) ∧
        ∀ q, ∀ φ ∈ allForms F U q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => φ (b t q)) ↔
      (∀ t, b t ∈ elements F U m) ∧
        ∀ l : (∀ q, (F.obj U).X q) →ₗ[ℝ] ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => l (b t) := by
  refine and_congr_right fun h => ⟨fun h' l => ?_, fun h' q φ ⟨l, hl⟩ => hl ▸
    h' (l.comp (LinearMap.proj q))⟩
  have e (t : N) : b t = Pi.single m (b t m) := funext fun q => by
    obtain rfl | hq := eq_or_ne q m
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, h t q hq]
  refine (h' m _ ⟨l.comp (LinearMap.single ℝ (fun q => (F.obj U).X q) m), rfl⟩).congr fun t => ?_
  exact congrArg l (e t)

theorem filteredSum_smul {U : Opens X} {q : ℤ} {κ : Type w} (r : ℝ) (f : κ → (F.obj U).X q) :
    filteredSum (fun k => plainFiltration F k U q) (fun j => r • f j) =
      r • filteredSum (fun k => plainFiltration F k U q) f := by
  rw [filteredSum_eq_finsum (k := 1) (plainFiltration_succ F 0 U q),
    filteredSum_eq_finsum (k := 1) (plainFiltration_succ F 0 U q), smul_finsum]

theorem cechDifferential_smul (m : ℤ) (r : ℝ) (c : CechFamily F V) :
    cechDifferential F (plainFiltration F) V m (r • c) =
      r • cechDifferential F (plainFiltration F) V m c := by
  funext p i q
  simp only [cechDifferential, Pi.smul_apply, map_smul, filteredSum_smul, smul_add,
    Finset.smul_sum, smul_comm r]

theorem cechAugmentation_smul {U : Opens X} (hV : ∀ i, V i ≤ U) (r : ℝ) (c : CechFamily F V) :
    cechAugmentation F (plainFiltration F) V hV (r • c) =
      r • cechAugmentation F (plainFiltration F) V hV c := by
  funext q
  simp only [cechAugmentation, Pi.smul_apply, map_smul, filteredSum_smul]

/-- **The finest structure.**  If all linear forms on the values are bounded, then for plain direct
sums descent in differentiable complexes is descent. -/
theorem satisfiesDifferentiableWeissDescent_allForms_iff :
    SatisfiesDifferentiableWeissDescent F (plainFiltration F) (allForms F) ↔
      SatisfiesCompletedWeissDescent F (plainFiltration F) := by
  refine ⟨satisfiesCompletedWeissDescent, fun h =>
    ⟨⟨hasDifferentiableValues_allForms, isDifferentiableFiltration_plain
      hasDifferentiableValues_allForms⟩, fun d N _ _ _ _ _ U ι V hV k => ?_⟩⟩
  obtain _ | k := k
  · have h1 := isQuasiIsoOn_smoothMaps d (N := N) (C := cochains F V) (D := elements F U)
      (dC := cechDifferential F (plainFiltration F) V)
      (dD := fun _ b q => (F.obj U).d (q - 1) q (b (q - 1)))
      (f := cechAugmentation F (plainFiltration F) V hV.1) ?_ cechDifferential_smul
      (fun m r a => funext fun q => map_smul _ _ _) (cechAugmentation_smul hV.1)
    · convert h1 using 2 with m m
      · ext c
        exact ⟨fun h => isSmoothCechFamily_iff.1 h.1, fun h =>
          ⟨isSmoothCechFamily_iff.2 h, fun _ _ _ _ => Or.inl rfl⟩⟩
      · ext b
        exact ⟨fun h => isSmoothFamily_iff.1 ⟨h.1, h.2.1⟩, fun h =>
          ⟨(isSmoothFamily_iff.2 h).1, (isSmoothFamily_iff.2 h).2, fun _ _ => Or.inl rfl⟩⟩
    · convert h.2 U ι V hV 0 using 2 with m m
      · ext c
        exact ⟨fun h => ⟨h, fun _ _ _ => Or.inl rfl⟩, fun h => h.1⟩
      · ext b
        exact ⟨fun h => ⟨h, fun _ => Or.inl rfl⟩, fun h => h.1⟩
  · have hk {W : Opens X} {q : ℤ} {a : (F.obj W).X q} (ha : a ∈ plainFiltration F (k + 1) W q) :
        a = 0 := ha.resolve_left k.succ_ne_zero
    refine isQuasiIsoOn_zero
      (fun m => Set.Subset.antisymm (fun c hc => funext fun t => funext fun p => funext fun i =>
        funext fun q => hk (hc.2 t p i q)) ?_)
      (fun m => Set.Subset.antisymm
        (fun b hb => funext fun t => funext fun q => hk (hb.2.2 t q)) ?_)
      (fun m => funext fun t => ?_) (fun m => funext fun t => funext fun q => map_zero _)
      (funext fun t => ?_)
    · rintro _ rfl
      exact ⟨isSmoothCechFamily_iff.2 ⟨fun _ => zero_mem _, fun l => by
        simpa using contMDiff_const⟩, fun _ _ _ _ => Or.inr rfl⟩
    · rintro _ rfl
      exact ⟨fun _ _ _ => rfl, fun _ φ _ => contMDiff_const (c := φ 0), fun _ _ => Or.inr rfl⟩
    · simpa using cechDifferential_smul (F := F) (V := V) m 0 0
    · simpa using cechAugmentation_smul (F := F) hV.1 0 0

end Finest

section Sequences

open SequenceAlgebra

/-- The constant algebra of real numbers satisfies descent in differentiable complexes. -/
theorem satisfiesDifferentiableWeissDescent_real :
    SatisfiesDifferentiableWeissDescent (ringData ℕ ℝ).algebra
      (plainFiltration (ringData ℕ ℝ).algebra) fun U p =>
        Set.range fun (l : ((ringData ℕ ℝ).algebra.obj U).X p →ₗ[ℝ] ℝ) a => l a :=
  satisfiesDifferentiableWeissDescent_allForms_iff.2
    (ConstantRing.satisfiesCompletedWeissDescent ℝ)

/-- The coordinates on the whole space and all linear forms on smaller open sets make the constant
algebra of sequences one with values in differentiable complexes. -/
theorem hasDifferentiableValues_sequences :
    HasDifferentiableValues (ringData ℕ Seq).algebra fun U p =>
      {φ | ∃ l : Seq →ₗ[ℝ] ℝ, (U = ⊤ → ∃ n, l = LinearMap.proj n) ∧
        φ = l.comp ((ringData ℕ Seq).S U p).subtype} :=
  hasDifferentiableValues_of_mul SequenceForms.isConvenientOn ConstantRing.isScalarlyBoundedMap_d
    SequenceForms.isScalarlyBounded_mul

/-- **Descent that is not differentiable.**  The constant algebra of sequences does not satisfy it
if only the coordinates are bounded on the whole space, and all linear forms on smaller open sets.
A curve of sequences whose coordinates are smooth passes through the unit sequences at times that
tend to zero, where it vanishes, but a linear form with value one on them would be continuous along
a lift of the curve to a cover by finite sets. -/
theorem not_satisfiesDifferentiableWeissDescent_sequences :
    ¬SatisfiesDifferentiableWeissDescent (ringData ℕ Seq).algebra
      (plainFiltration (ringData ℕ Seq).algebra) fun U p =>
        {φ | ∃ l : Seq →ₗ[ℝ] ℝ, (U = ⊤ → ∃ n, l = LinearMap.proj n) ∧
          φ = l.comp ((ringData ℕ Seq).S U p).subtype} := by
  intro h
  let F := (ringData ℕ Seq).algebra
  let L (U : Opens ℕ) (q : ℤ) (l : Seq →ₗ[ℝ] ℝ) : (F.obj U).X q →ₗ[ℝ] ℝ :=
    l.comp ((ringData ℕ Seq).S U q).subtype
  let γ (t : EuclideanSpace ℝ (Fin 1)) : Seq := fun n => SpecialCurve.weight n (t 0)
  let x (t : EuclideanSpace ℝ (Fin 1)) : ∀ q, (F.obj ⊤).X q := Pi.single 0 (ringElement ⊤ (γ t))
  have hx (q : ℤ) (l : Seq →ₗ[ℝ] ℝ) (hl : (⊤ : Opens ℕ) = ⊤ → ∃ n, l = LinearMap.proj n) :
      ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun t => L ⊤ q l (x t q) := by
    obtain ⟨n, rfl⟩ := hl rfl
    obtain rfl | hq := eq_or_ne q 0
    · exact ((SpecialCurve.contDiff_weight n).comp (by fun_prop)).contMDiff
    · have h0 (t) : x t q = 0 := Pi.single_eq_of_ne hq _
      simpa only [h0, map_zero] using contMDiff_const
  obtain ⟨c, hc, -, y, -, e⟩ := (h.2 1 _ ⊤ _ _ isWeissCover_finsets 0).exists_cocycle 0 x
    ⟨fun t q hq => Pi.single_eq_of_ne hq _, fun q φ ⟨l, hl, hφ⟩ => hφ ▸ hx q l hl,
      fun _ _ => Or.inl rfl⟩ (funext fun t => funext fun q => d_eq_zero rfl _ _ _)
  obtain ⟨W, hW, hfin⟩ := hc.1.2.1 1 0
  have hT : {A : Finset ℕ | ∃ t ∈ W, c t 0 (fun _ => A) 0 ≠ 0}.Finite :=
    (hfin.preimage (f := fun A => (⟨0, fun _ => A⟩ : Σ p : ℕ, Fin (p + 1) → Finset ℕ))
      fun A _ A' _ h => congrFun (eq_of_heq (Sigma.mk.inj h).2) 0).subset
        fun A ⟨t, htW, ht⟩ => ⟨t, htW, fun h => ht (h.resolve_left one_ne_zero)⟩
  -- the linear form is continuous along the lift
  let g (t : EuclideanSpace ℝ (Fin 1)) : ℝ :=
    ∑ A ∈ hT.toFinset, L _ 0 total (c t 0 (fun _ => A) 0)
  have hg : Continuous g := continuous_finsetSum _ fun A _ =>
    (hc.1.2.2 0 (fun _ => A) 0 _ ⟨total, fun h => by
      obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset A
      exact (hn ((h.ge.trans (iInf_le _ 0) : (⊤ : Opens ℕ) ≤ _) (Set.mem_univ n))).elim,
        rfl⟩).continuous
  have hgW {t : EuclideanSpace ℝ (Fin 1)} (ht : t ∈ W) : g t = total (γ t) := by
    have h1 := (sub_eq_zero.1 ((congrFun (congrFun e t) 0).trans (d_eq_zero rfl _ _ _))).symm
    have h2 : x t 0 = ∑ᶠ A : Finset ℕ, (F.extend ((iInf_le _ 0).trans
        (isWeissCover_finsets.1 A))).f 0 (c t 0 (fun _ => A) 0) :=
      h1.trans (filteredSum_eq_finsum (k := 1) (plainFiltration_succ _ 0 _ _) _)
    have h3 : total (γ t) = ∑ᶠ A : Finset ℕ, L _ 0 total (c t 0 (fun _ => A) 0) :=
      (congrArg (L ⊤ 0 total) h2).trans ((L ⊤ 0 total).toAddMonoidHom.map_finsum
        (hT.subset fun A hA => ⟨t, ht, fun h => hA (by dsimp only; rw [h, map_zero])⟩))
    rw [h3, finsum_eq_sum_of_support_subset (s := hT.toFinset) _ fun A hA => ?_]
    exact hT.mem_toFinset.2 ⟨t, ht, fun h => hA (by dsimp only; rw [h, map_zero])⟩
  -- along the curve it is not
  let s (n : ℕ) : EuclideanSpace ℝ (Fin 1) := (2⁻¹ : ℝ) ^ n • EuclideanSpace.single 0 1
  have hs : Filter.Tendsto s Filter.atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num)).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have h0 : γ 0 = 0 := funext SpecialCurve.weight_zero
  have h1 (n : ℕ) : γ (s n) = Pi.single n 1 := by
    have hn : (s n) 0 = 2⁻¹ ^ n := by simp [s]
    funext j
    change SpecialCurve.weight j (s n 0) = _
    rw [hn]
    obtain rfl | hj := eq_or_ne j n
    · rw [SpecialCurve.weight_self, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj]
      by_contra h
      exact hj (SpecialCurve.eq_of_weight_ne_zero h
        ((SpecialCurve.weight_self n).trans_ne one_ne_zero))
  have h2 := (hg.tendsto 0).comp hs
  rw [hgW (mem_of_mem_nhds hW), h0, map_zero] at h2
  refine zero_ne_one (tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_))
  filter_upwards [hs hW] with n hn
  rw [Function.comp_apply, hgW hn, h1, total_single]

/-- **A product that is not smooth.**  Under the coordinates of `a + wild a` the sequences are a
convenient vector space, so that their constant algebra has smooth extension maps and the
quasi-isomorphisms on smooth maps.  It does not satisfy descent in differentiable complexes, as the
product with the first unit sequence is not bounded. -/
theorem not_satisfiesDifferentiableWeissDescent_wild :
    ¬SatisfiesDifferentiableWeissDescent (ringData ℕ Seq).algebra
      (plainFiltration (ringData ℕ Seq).algebra)
      (ConstantRing.forms fun (n : ℕ) (a : Seq) => (a + wild a) n) := fun h => by
  let b (n : ℕ) : Seq := (n : ℝ) • (Pi.single n 1 - step)
  have hb (n : ℕ) : b n + wild (b n) = (n : ℝ) • Pi.single n 1 := by
    rw [wild_apply, map_smul, map_sub, total_single, total_step, sub_zero, smul_eq_mul, mul_one,
      ← smul_add, sub_add_cancel]
  have hb' (n : ℕ) : b n * Pi.single 0 1 = -(n : ℝ) • Pi.single 0 1 := by
    funext i
    obtain rfl | hi := eq_or_ne i 0
    · obtain rfl | hn := eq_or_ne n 0
      · simp [b]
      · simp [b, hn.symm, step_zero]
    · simp [hi]
  have h1 : IsScalarlyBounded (fun (n : ℕ) (a : Seq) => (a + wild a) n) (Set.range b) := fun i => by
    refine ⟨i, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [hb]
    obtain rfl | hi := eq_or_ne i n
    · simp
    · simp [hi]
  obtain ⟨C, hC⟩ := (satisfiesDifferentiableWeissDescent_ring_iff.1 h).2 _ {Pi.single 0 1} h1
    (fun i => ⟨_, by rintro _ rfl; exact le_rfl⟩) 1
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine hn.not_ge ((le_abs_self _).trans ?_)
  have h2 := hC _ ⟨_, ⟨n, rfl⟩, _, rfl, rfl⟩
  simpa [hb', wild_apply, total_single, step] using h2

/-- **Functions that are not linear** give no differentiable complexes, not even on values that are
zero. -/
theorem not_satisfiesDifferentiableWeissDescent_zero :
    ¬SatisfiesDifferentiableWeissDescent (ringData ℕ PUnit).algebra
      (plainFiltration (ringData ℕ PUnit).algebra) fun _ _ => {fun _ => 1} := fun h => by
  have h1 := (h.1.1.1 ⊤ 0).map_add ⟨_, rfl⟩ 0 trivial 0 trivial
  norm_num at h1

end Sequences

end FurtherNotions.PrefactorizationAlgebra.DifferentiableDescentTests
