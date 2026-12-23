import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AffineLocal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.Models
import Canon.Lemmas.DerivedGeometry.Sieves.BaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Localisation

/-!
# Animated algebras glue along a common localisation

A map of semifree algebras that localises homology at a cycle gives a localisation of animated
algebras, and conversely.  So, when semifree algebras model animated algebras, two animated
algebras with a common localisation are localisations of one: model the cospan by maps of semifree
algebras and glue the models.

## Main results

* `DerivedGeometry.IsLocalisationAt.isInvertibleEdge_of_compStruct`: localisations are unique.
* `DerivedGeometry.isLocalisationAt_toAnimated_iff`: localisations of homology are localisations.
* `DerivedGeometry.hasGluedAlgebras_piZero`: animated algebras glue.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section General

variable {B : SSet.{u + 1}} [SSet.Quasicategory B] {π : B ⟶ nerve (CommAlgCat.{u} k)}

/-- An element that becomes invertible along an invertible edge is invertible. -/
theorem isUnit_of_isUnit_edgeMap {x y : B _⦋0⦌} {w : SSet.Edge x y}
    (hw : InfinityCat.IsInvertibleEdge w) {r : pointRing π (𝟙 B) x}
    (h : IsUnit ((edgeMap π w).hom r)) : IsUnit r := by
  have := isIso_edgeMap π hw
  have e : (inv (edgeMap π w)).hom ((edgeMap π w).hom r) = r :=
    congrArg (fun F : pointRing π (𝟙 B) x ⟶ pointRing π (𝟙 B) x ↦ F.hom r)
      (IsIso.hom_inv_id (edgeMap π w))
  rw [← e]
  exact h.map (inv (edgeMap π w)).hom

/-- An invertible edge followed by a localisation is a localisation. -/
theorem IsLocalisationAt.of_isInvertibleEdge_comp {s' s t : B _⦋0⦌} {w : SSet.Edge s' s}
    (hw : InfinityCat.IsInvertibleEdge w) {e : SSet.Edge s t} {r' : pointRing π (𝟙 B) s'}
    (he : IsLocalisationAt π e ((edgeMap π w).hom r')) {e' : SSet.Edge s' t}
    (σ : SSet.Edge.CompStruct w e e') : IsLocalisationAt π e' r' := by
  have hπ := innerFibration_of_quasicategory_nerve π
  have := isIso_edgeMap π hw
  have hcomp : edgeMap π w ≫ edgeMap π e = edgeMap π e' := edgeMap_comp π σ
  refine ⟨?_, ?_, fun T g hg ↦ ?_⟩
  · rw [← σ.d₁]
    refine IsCoCartesianEdge.long_of_triangle hπ σ.simplex ?_ ?_
    · rw [σ.d₂]
      exact isCoCartesianEdge_of_isInvertibleEdge hπ w
        ((IsInvertibleEdge.nonempty_invStruct hw).map fun I ↦ I.ofEq rfl)
    · rw [σ.d₀]
      exact he.isCoCartesian
  · rw [← hcomp]
    exact he.isUnit
  · obtain ⟨h, hh, hu⟩ := he.existsUnique T (inv (edgeMap π w) ≫ g) (by
      have e : (inv (edgeMap π w)).hom ((edgeMap π w).hom r') = r' :=
        congrArg (fun F : pointRing π (𝟙 B) s' ⟶ pointRing π (𝟙 B) s' ↦ F.hom r')
          (IsIso.hom_inv_id (edgeMap π w))
      change IsUnit (g.hom ((inv (edgeMap π w)).hom ((edgeMap π w).hom r')))
      rwa [e])
    refine ⟨h, ?_, fun h' hh' ↦ hu h' ?_⟩
    · beta_reduce at hh ⊢
      rw [← hcomp, Category.assoc, hh, IsIso.hom_inv_id_assoc]
    · beta_reduce at hh' ⊢
      rw [← cancel_epi (edgeMap π w), ← Category.assoc, hcomp, hh', IsIso.hom_inv_id_assoc]

/-- **Localisations are unique.** A factorisation of one localisation through another at the same
element is invertible. -/
theorem IsLocalisationAt.isInvertibleEdge_of_compStruct {s t t' : B _⦋0⦌} {e : SSet.Edge s t}
    {e' : SSet.Edge s t'} {r : pointRing π (𝟙 B) s} (he : IsLocalisationAt π e r)
    (he' : IsLocalisationAt π e' r) {w : SSet.Edge t t'} (σ : SSet.Edge.CompStruct e w e') :
    InfinityCat.IsInvertibleEdge w := by
  have hπ := innerFibration_of_quasicategory_nerve π
  obtain ⟨c, hc, hce, hinit⟩ := exists_isStronglyInitial_unitArrows π e he.isCoCartesian r
    he.isUnit he.existsUnique
  obtain ⟨c', hc', hce', hinit'⟩ := exists_isStronglyInitial_unitArrows π e' he'.isCoCartesian r
    he'.isUnit he'.existsUnique
  obtain rfl : (sliceEnd s).app _ c = t := by
    rw [← (sliceEdge c).tgt_eq, hce, e.tgt_eq]
  obtain rfl : (sliceEnd s).app _ c' = t' := by
    rw [← (sliceEdge c').tgt_eq, hce', e'.tgt_eq]
  obtain rfl : sliceEdge c = e := SSet.Edge.ext hce
  obtain rfl : sliceEdge c' = e' := SSet.Edge.ext hce'
  obtain ⟨ε, hε⟩ := exists_edge_of_compStruct σ
  obtain ⟨τ, hτ⟩ := exists_lift_arm (P := unitArrows π ![r]) (SSet.yonedaEquiv.symm ε.edge)
    (by rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ε.src_eq])
    (by rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ε.tgt_eq])
  have hmem : ε.edge ∈ (fullSubcomplex (slice s) (unitArrows π ![r])).obj (op ⦋1⦌) := by
    have h := congrArg SSet.yonedaEquiv hτ
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rw [← h]
    exact (SSet.yonedaEquiv τ).2
  let δ : SSet.Edge (X := (fullSubcomplex (slice s) (unitArrows π ![r]) : SSet.{u + 1}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩ ⟨c', (vertex_mem_fullSubcomplex_iff _).2 hc'⟩ :=
    SSet.Edge.mk ⟨ε.edge, hmem⟩ (Subtype.ext ε.src_eq) (Subtype.ext ε.tgt_eq)
  exact InfinityCat.isInvertibleEdge_of_edge_eq hε
    ((hinit.isInvertibleEdge hinit' δ).map ((fullSubcomplex (slice s) _).ι ≫ sliceEnd s))

/-- Two localisations with a common end, of one algebra at an element and at its complement, form
a cospan of initial arrows. -/
theorem exists_cospanLift_of_compStruct {b₀ C₁ C₂ C₀ : B _⦋0⦌} {a : SSet.Edge C₁ C₀}
    {b : SSet.Edge C₂ C₀} {d₁ : SSet.Edge b₀ C₁} {d₂ : SSet.Edge b₀ C₂} {d₀ : SSet.Edge b₀ C₀}
    (σ₁ : SSet.Edge.CompStruct d₁ a d₀) (σ₂ : SSet.Edge.CompStruct d₂ b d₀)
    {ρ : pointRing π (𝟙 B) b₀} (h₁ : IsLocalisationAt π d₁ ρ)
    (h₂ : IsLocalisationAt π d₂ (1 - ρ))
    (ha : IsLocalisationAt π a (1 - (edgeMap π d₁).hom ρ)) :
    ∃ (r : ∀ c : (slice b₀) _⦋0⦌, pointRing π (sliceEnd b₀) c)
      (c : CospanLift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge)
        (sliceEnd b₀)),
      IsNaturalElement π (sliceEnd b₀) r ∧
        c.IsInitialIn (unitLocus π (sliceEnd b₀) r)
          (unitLocus π (sliceEnd b₀) fun x ↦ 1 - r x) := by
  have hπ := innerFibration_of_quasicategory_nerve π
  let r : ∀ c : (slice b₀) _⦋0⦌, pointRing π (sliceEnd b₀) c :=
    fun c ↦ (edgeMap π (sliceEdge c)).hom ρ
  have hr : IsNaturalElement π (sliceEnd b₀) r := fun {x y} e ↦
    congrArg (fun F : pointRing π (𝟙 B) b₀ ⟶ pointRing π (𝟙 B) ((sliceEnd b₀).app _ y) ↦ F.hom ρ)
      (edgeMap_sliceEdge_comp π e)
  have hs₁ : unitArrows π ![ρ] = unitLocus π (sliceEnd b₀) r := Set.ext fun c ↦
    ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi, fun h ↦ ⟨0, h⟩⟩
  have hs₂ : unitArrows π ![1 - ρ] = unitLocus π (sliceEnd b₀) fun x ↦ 1 - r x :=
    Set.ext fun c ↦ by
      refine Iff.trans ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi, fun h ↦ ⟨0, h⟩⟩
        (show IsUnit ((edgeMap π (sliceEdge c)).hom (1 - ρ)) ↔ _ from ?_)
      rw [map_sub, map_one]
      rfl
  obtain ⟨c₁, hc₁, hce₁, hinit₁⟩ := exists_isStronglyInitial_unitArrows π d₁ h₁.isCoCartesian ρ
    h₁.isUnit h₁.existsUnique
  obtain ⟨c₂, hc₂, hce₂, hinit₂⟩ := exists_isStronglyInitial_unitArrows π d₂ h₂.isCoCartesian
    (1 - ρ) h₂.isUnit h₂.existsUnique
  obtain ⟨c₀, hc₀, hce₀⟩ := exists_sliceEdge_eq d₀
  obtain rfl : (sliceEnd b₀).app _ c₁ = C₁ := by rw [← (sliceEdge c₁).tgt_eq, hce₁, d₁.tgt_eq]
  obtain rfl : (sliceEnd b₀).app _ c₂ = C₂ := by rw [← (sliceEdge c₂).tgt_eq, hce₂, d₂.tgt_eq]
  obtain rfl : (sliceEnd b₀).app _ c₀ = C₀ := hc₀
  obtain rfl : sliceEdge c₁ = d₁ := SSet.Edge.ext hce₁
  obtain rfl : sliceEdge c₂ = d₂ := SSet.Edge.ext hce₂
  obtain rfl : sliceEdge c₀ = d₀ := SSet.Edge.ext hce₀
  obtain ⟨ε₁, hε₁⟩ := exists_edge_of_compStruct σ₁
  obtain ⟨ε₂, hε₂⟩ := exists_edge_of_compStruct σ₂
  let d : CospanLift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge)
      (sliceEnd b₀) :=
    { arm₁ := SSet.yonedaEquiv.symm ε₁.edge
      arm₂ := SSet.yonedaEquiv.symm ε₂.edge
      fac₁ := by rw [← hε₁]; exact SSet.yonedaEquiv_symm_comp _ _
      fac₂ := by rw [← hε₂]; exact SSet.yonedaEquiv_symm_comp _ _
      ends := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, ε₁.tgt_eq, ε₂.tgt_eq] }
  have e₁ : d.start₁ = c₁ := by
    rw [CospanLift.start₁, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ε₁.src_eq]
  have e₂ : d.start₂ = c₂ := by
    rw [CospanLift.start₂, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ε₂.src_eq]
  have e₀ : d.apex = c₀ := by
    rw [CospanLift.apex, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ε₁.tgt_eq]
  have congrInit : ∀ {P Q : Set ((slice b₀) _⦋0⦌)} (hPQ : P = Q) {x x' : (slice b₀) _⦋0⦌}
      (hxx : x' = x) {hxP : x ∈ (fullSubcomplex (slice b₀) P).obj (op ⦋0⦌)}
      {hxP' : x' ∈ (fullSubcomplex (slice b₀) Q).obj (op ⦋0⦌)},
      IsStronglyInitial (X := (fullSubcomplex (slice b₀) P : SSet.{u + 1})) ⟨x, hxP⟩ →
        IsStronglyInitial (X := (fullSubcomplex (slice b₀) Q : SSet.{u + 1})) ⟨x', hxP'⟩ := by
    intro P Q hPQ x x' hxx hxP hxP' h
    subst hPQ
    subst hxx
    exact h
  have hclosed₁ : ∀ {x y : (slice b₀) _⦋0⦌}, SSet.Edge x y →
      x ∈ unitLocus π (sliceEnd b₀) r → y ∈ unitLocus π (sliceEnd b₀) r :=
    fun e ↦ hr.mem_unitLocus_of_edge e
  have hclosed₂ : ∀ {x y : (slice b₀) _⦋0⦌}, SSet.Edge x y →
      x ∈ (unitLocus π (sliceEnd b₀) fun x ↦ 1 - r x) →
        y ∈ unitLocus π (sliceEnd b₀) fun x ↦ 1 - r x :=
    fun e ↦ IsNaturalElement.mem_unitLocus_of_edge hr.one_sub e
  have hm₁ : c₁ ∈ unitLocus π (sliceEnd b₀) r := hs₁ ▸ hc₁
  have hm₂ : c₂ ∈ unitLocus π (sliceEnd b₀) fun x ↦ 1 - r x := hs₂ ▸ hc₂
  have hloc : IsLocalisationAt π (ε₁.map (sliceEnd b₀))
      ((fun x ↦ 1 - r x) c₁) := by
    rw [show ε₁.map (sliceEnd b₀) = a from SSet.Edge.ext hε₁]
    exact ha
  have hm₀ : c₀ ∈ unitLocus π (sliceEnd b₀) r ∩ unitLocus π (sliceEnd b₀) fun x ↦ 1 - r x :=
    ⟨hclosed₁ ε₁ hm₁, hclosed₂ ε₂ hm₂⟩
  have hinit₀ := hloc.isStronglyInitial_push (leftFibrations_sliceEnd b₀) hr.one_sub
    (P := unitLocus π (sliceEnd b₀) r) (hx := hm₁) (congrInit hs₁ rfl hinit₁) ε₁ hm₀
  exact ⟨r, d, hr,
    { closed₁ := hclosed₁
      closed₂ := hclosed₂
      mem₁ := by rw [e₁]; exact hm₁
      mem₂ := by rw [e₂]; exact hm₂
      mem₀ := by rw [e₀]; exact hm₀
      initial₁ := congrInit hs₁ e₁ hinit₁
      initial₂ := congrInit hs₂ e₂ hinit₂
      initial₀ := congrInit rfl e₀ hinit₀ }⟩

/-- Edges compose up to a triangle. -/
theorem exists_compStruct {x y z : B _⦋0⦌} (e : SSet.Edge x y) (e' : SSet.Edge y z) :
    ∃ d : SSet.Edge x z, edgeClass d = edgeClass e ≫ edgeClass e' ∧
      Nonempty (SSet.Edge.CompStruct e e' d) := by
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (edgeClass e ≫ edgeClass e')
  exact ⟨d, hd, (TwoCells.nonempty_compStruct_iff e e' d).2 hd.symm⟩

/-- Composites of one class give one map of algebras. -/
theorem edgeMap_comp_congr {x y y' z : B _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge y z}
    {d : SSet.Edge x y'} {d' : SSet.Edge y' z}
    (h : edgeClass e ≫ edgeClass e' = edgeClass d ≫ edgeClass d') :
    edgeMap π e ≫ edgeMap π e' = edgeMap π d ≫ edgeMap π d' := by
  obtain ⟨m, hm, ⟨σ⟩⟩ := exists_compStruct e e'
  obtain ⟨σ'⟩ := (TwoCells.nonempty_compStruct_iff d d' m).2 (h.symm.trans hm.symm)
  rw [edgeMap_comp π σ, edgeMap_comp π σ']

/-- Composites of one class give one map on elements. -/
theorem edgeMap_edgeMap_congr {x y y' z : B _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge y z}
    {d : SSet.Edge x y'} {d' : SSet.Edge y' z}
    (h : edgeClass e ≫ edgeClass e' = edgeClass d ≫ edgeClass d') (a : pointRing π (𝟙 B) x) :
    (edgeMap π e').hom ((edgeMap π e).hom a) = (edgeMap π d').hom ((edgeMap π d).hom a) :=
  congrArg (fun F ↦ F.hom a) (edgeMap_comp_congr (π := π) h)

/-- The class of an invertible edge is invertible. -/
theorem isIso_edgeClass {x y : B _⦋0⦌} {e : SSet.Edge x y} (he : InfinityCat.IsInvertibleEdge e) :
    IsIso (edgeClass e) :=
  (SSet.isInvertibleEdge_iff_isIso_homMk e).1 ((InfinityCat.isInvertibleEdge_iff_edge _).1 he)

/-- An edge of invertible class is invertible. -/
theorem isInvertibleEdge_of_isIso_edgeClass {x y : B _⦋0⦌} {e : SSet.Edge x y}
    (he : IsIso (edgeClass e)) : InfinityCat.IsInvertibleEdge e :=
  (InfinityCat.isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk e).2 he)

/-- An edge equivalent to a localisation is a localisation. -/
theorem IsLocalisationAt.of_square {x z C C₀ : B _⦋0⦌} {f : SSet.Edge x z} {w : SSet.Edge x C}
    {w₀ : SSet.Edge z C₀} {e : SSet.Edge C C₀} (hw : InfinityCat.IsInvertibleEdge w)
    (hw₀ : InfinityCat.IsInvertibleEdge w₀) {s : pointRing π (𝟙 B) x}
    (he : IsLocalisationAt π e ((edgeMap π w).hom s))
    (h : edgeClass f ≫ edgeClass w₀ = edgeClass w ≫ edgeClass e) : IsLocalisationAt π f s := by
  have := isIso_edgeClass hw₀
  obtain ⟨j₀, hj₀⟩ := TwoCells.exists_homMk_eq (inv (edgeClass w₀))
  have hj₀i : InfinityCat.IsInvertibleEdge j₀ := isInvertibleEdge_of_isIso_edgeClass (by
    change IsIso (SSet.Truncated.HomotopyCategory.homMk j₀.toTruncated)
    rw [hj₀]
    infer_instance)
  obtain ⟨e', he', ⟨σ⟩⟩ := exists_compStruct w e
  obtain ⟨σ'⟩ := (TwoCells.nonempty_compStruct_iff e' j₀ f).2 (by
    change edgeClass e' ≫ _ = _
    rw [he', ← h, hj₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  exact (he.of_isInvertibleEdge_comp hw σ).comp_isInvertibleEdge hj₀i σ'

/-- A cospan equivalent to two localisations of one algebra under a common end lifts to a cospan
of initial arrows. -/
theorem exists_cospanLift_of_models {b₀ x x' y z C₁ C₂ C₀ : B _⦋0⦌} {P : SSet.Edge b₀ x'}
    {Q : SSet.Edge b₀ y} {J : SSet.Edge x x'} {U : SSet.Edge x' z} {F : SSet.Edge x z}
    {G : SSet.Edge y z} {w₁ : SSet.Edge x C₁} {w₂ : SSet.Edge y C₂} {w₀ : SSet.Edge z C₀}
    {a : SSet.Edge C₁ C₀} {b : SSet.Edge C₂ C₀} (hJ : InfinityCat.IsInvertibleEdge J)
    (hw₁ : InfinityCat.IsInvertibleEdge w₁) (hw₂ : InfinityCat.IsInvertibleEdge w₂)
    (hJU : edgeClass J ≫ edgeClass U = edgeClass F)
    (hPQ : edgeClass P ≫ edgeClass U = edgeClass Q ≫ edgeClass G)
    (hF : edgeClass F ≫ edgeClass w₀ = edgeClass w₁ ≫ edgeClass a)
    (hG : edgeClass G ≫ edgeClass w₀ = edgeClass w₂ ≫ edgeClass b)
    {ρ : pointRing π (𝟙 B) b₀} (hP : IsLocalisationAt π P ρ)
    (hQ : IsLocalisationAt π Q (1 - ρ)) {s : pointRing π (𝟙 B) x}
    (hρ : (edgeMap π P).hom ρ = (edgeMap π J).hom s)
    (ha : IsLocalisationAt π a (1 - (edgeMap π w₁).hom s)) :
    ∃ (r : ∀ c : (slice b₀) _⦋0⦌, pointRing π (sliceEnd b₀) c)
      (c : CospanLift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge)
        (sliceEnd b₀)),
      IsNaturalElement π (sliceEnd b₀) r ∧
        c.IsInitialIn (unitLocus π (sliceEnd b₀) r)
          (unitLocus π (sliceEnd b₀) fun x ↦ 1 - r x) := by
  have := isIso_edgeClass hJ
  have := isIso_edgeClass hw₁
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (inv (edgeClass J) ≫ edgeClass w₁)
  have hjm : edgeClass J ≫ edgeClass m = edgeClass w₁ := by
    change edgeClass J ≫ SSet.Truncated.HomotopyCategory.homMk m.toTruncated = _
    rw [hm, IsIso.hom_inv_id_assoc]
  have hmi : InfinityCat.IsInvertibleEdge m := isInvertibleEdge_of_isIso_edgeClass (by
    change IsIso (SSet.Truncated.HomotopyCategory.homMk m.toTruncated)
    rw [hm]
    infer_instance)
  obtain ⟨d₁, hd₁, ⟨σ₁⟩⟩ := exists_compStruct P m
  obtain ⟨d₂, hd₂, ⟨σ₂⟩⟩ := exists_compStruct Q w₂
  obtain ⟨d₀, hd₀, ⟨τ₁⟩⟩ := exists_compStruct d₁ a
  have hum : edgeClass m ≫ edgeClass a = edgeClass U ≫ edgeClass w₀ := by
    rw [← cancel_epi (edgeClass J), ← Category.assoc, hjm, ← hF, ← Category.assoc, hJU]
  obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff d₂ b d₀).2 (by
    change edgeClass d₂ ≫ edgeClass b = edgeClass d₀
    rw [hd₀, hd₁, hd₂, Category.assoc, Category.assoc, hum, ← hG, ← Category.assoc,
      ← Category.assoc, hPQ])
  have hρ₁ : (edgeMap π d₁).hom ρ = (edgeMap π w₁).hom s := by
    obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff J m w₁).2 hjm
    rw [← edgeMap_comp π σ₁, ← edgeMap_comp π σ]
    change (edgeMap π m).hom ((edgeMap π P).hom ρ) = (edgeMap π m).hom ((edgeMap π J).hom s)
    rw [hρ]
  exact exists_cospanLift_of_compStruct τ₁ τ₂ (hP.comp_isInvertibleEdge hmi σ₁)
    (hQ.comp_isInvertibleEdge hw₂ σ₂) (by rw [hρ₁]; exact ha)

end General

variable [Algebra ℚ k] {X Y Z : (semifreeAlgebras k).Obj}

omit [Algebra ℚ k] in
/-- The edge of a composite of maps is the composite of their edges. -/
theorem nonempty_compStruct_dgEdge (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    Nonempty (SSet.Edge.CompStruct (dgEdge f) (dgEdge g) (dgEdge (f ≫ g))) :=
  ((nerve.nonempty_compStruct_iff (homOfMap f : X ⟶ Y) (homOfMap g : Y ⟶ Z)
    (homOfMap (f ≫ g) : X ⟶ Z)).2 (homOfMap_comp f g).symm).map
      fun t ↦ t.map (CoherentNerve.ofNerve _)

omit [Algebra ℚ k] in
/-- The map of the edge of a map is the map. -/
theorem simplexMap_dgEdge (f : X.1 ⟶ Y.1) :
    simplexMap ((dgEdge f).edge : (DGAlgebra k).obj (op ⦋1⦌)) (Fin.zero_le (1 : Fin 2)) = f :=
  (congrArg underlyingAlgMap (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans
    (underlyingAlgMap_homOfMap f)

/-- The component of a cycle in `π₀` of the animated algebra of a semifree algebra. -/
def animatedClass (X : (semifreeAlgebras k).Obj) : X.1.zeroCycles →ₐ[k]
    pointRing (animatedAlgebras.piZero k) (𝟙 _) ((toAnimated k).app _ (dgVertex X)) :=
  (toAnimatedPiZeroIso (dgVertex X)).hom.hom.comp
    ((constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm).hom.comp
      (CommDGAlgCat.toZeroHomology X.1))

/-- Classes of degree zero are the elements of `π₀`. -/
theorem bijective_homologyZero_to_piZero (X : (semifreeAlgebras k).Obj) :
    Function.Bijective ((constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm) ≫
      (toAnimatedPiZeroIso (dgVertex X)).hom).hom := by
  have h : IsIso (constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_constantsClass X) inferInstance
  exact (ConcreteCategory.bijective_of_isIso (toAnimatedPiZeroIso (dgVertex X)).hom).comp
    (ConcreteCategory.bijective_of_isIso
      (constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm))

/-- Every element is the component of a cycle. -/
theorem animatedClass_surjective (X : (semifreeAlgebras k).Obj) :
    Function.Surjective (animatedClass X) :=
  (bijective_homologyZero_to_piZero X).2.comp Ideal.Quotient.mk_surjective

/-- Components agree exactly when the classes do. -/
theorem animatedClass_eq_iff (X : (semifreeAlgebras k).Obj) {a b : X.1.zeroCycles} :
    animatedClass X a = animatedClass X b ↔
      CommDGAlgCat.zeroCycleClass X.1 a = CommDGAlgCat.zeroCycleClass X.1 b :=
  (bijective_homologyZero_to_piZero X).1.eq_iff.trans
    (CommDGAlgCat.zeroClassEquiv X.1).injective.eq_iff.symm

/-- A component is invertible exactly when the class is. -/
theorem isUnit_animatedClass_iff (X : (semifreeAlgebras k).Obj) (a : X.1.zeroCycles) :
    IsUnit (animatedClass X a) ↔ IsUnit (CommDGAlgCat.zeroCycleClass X.1 a) :=
  (MulEquiv.isUnit_map (AlgEquiv.ofBijective _ (bijective_homologyZero_to_piZero X)).toMulEquiv
    (x := CommDGAlgCat.toZeroHomology X.1 a)).trans
    (MulEquiv.isUnit_map (CommDGAlgCat.zeroClassEquiv X.1).toMulEquiv).symm

/-- Components are natural in maps of semifree algebras. -/
theorem edgeMap_animatedClass (f : X.1 ⟶ Y.1) (a : X.1.zeroCycles) :
    (edgeMap (animatedAlgebras.piZero k) ((dgEdge f).map (toAnimated k))).hom (animatedClass X a) =
      animatedClass Y (CommDGAlgCat.zeroCyclesMap f a) := by
  have h : (constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm) ≫
      edgeMap (dgAlgebraPiZero k) (dgEdge f) =
      CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap f) ≫
        constantsClass Y ≫ eqToHom (pointRing_dgVertex Y).symm := by
    rw [edgeMap_dgEdge, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      reassoc_of% constantsClass_naturality]
  have hn := edgeMap_natural (dgAlgebraPiZero k) (toAnimated k) (animatedAlgebras.piZero k)
    toAnimatedPiZeroIso
    (fun e ↦ naturalOnEdges_toAnimatedPiZeroIso e)
    (dgEdge f)
  refine (congrArg (fun F ↦ F.hom ((constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm).hom
    (CommDGAlgCat.toZeroHomology X.1 a))) hn).symm.trans ?_
  exact congrArg (toAnimatedPiZeroIso (dgVertex Y)).hom.hom
    (congrArg (fun F ↦ F.hom (CommDGAlgCat.toZeroHomology X.1 a)) h)

/-- The edge of the localisation of a semifree algebra is a localisation. -/
theorem isLocalisationAt_localisation (hT : InfinityCat.IsEquivalence (toAnimated k))
    (X : (semifreeAlgebras k).Obj) (a : X.1.zeroCycles) :
    IsLocalisationAt (animatedAlgebras.piZero k)
      ((dgEdge (Y := Localisation.obj X a) (Localisation.incl a)).map (toAnimated k))
      (animatedClass X a) := by
  obtain ⟨h₁, h₂⟩ := invertsUniversally_map_localisation X a
  exact ⟨isCoCartesianEdge_toAnimated_app hT (Localisation.isCoCartesianEdge_incl X a), h₁, h₂⟩

/-- **Localisations of homology are localisations of animated algebras**, and conversely. -/
theorem isLocalisationAt_toAnimated_iff (hT : InfinityCat.IsEquivalence (toAnimated k))
    (f : X.1 ⟶ Y.1) (c : X.1.zeroCycles) :
    IsLocalisationAt (animatedAlgebras.piZero k) ((dgEdge f).map (toAnimated k))
        (animatedClass X c) ↔
      ∀ m, CommDGAlgCat.IsHomologyLocalization f c m := by
  have := animatedAlgebras.quasicategory k
  have hg := isLocalisationAt_localisation hT X c
  have triangle : ∀ l : (Localisation.obj X c).1 ⟶ Y.1, Localisation.incl c ≫ l = f →
      Nonempty (SSet.Edge.CompStruct
        ((dgEdge (Y := Localisation.obj X c) (Localisation.incl c)).map (toAnimated k))
        ((dgEdge l).map (toAnimated k)) ((dgEdge f).map (toAnimated k))) := fun l hl ↦ by
    subst hl
    exact (nonempty_compStruct_dgEdge (Y := Localisation.obj X c) (Localisation.incl c) l).map
      fun t ↦ t.map (toAnimated k)
  constructor
  · intro hf m
    have hu := hf.isUnit
    rw [edgeMap_animatedClass, isUnit_animatedClass_iff] at hu
    obtain ⟨l, hl⟩ := Localisation.exists_lift f c hu
    obtain ⟨t⟩ := triangle l hl
    have hq := isHomologyBijective_simplexMap (dgEdge (X := Localisation.obj X c) l)
      (hg.isInvertibleEdge_of_compStruct hf t)
    rw [simplexMap_dgEdge (X := Localisation.obj X c) l] at hq
    rw [← hl]
    exact (Localisation.isHomologyLocalization_incl c m).comp_bijective l
      (hq.bijective_homologyModuleMap m)
  · intro hf
    obtain ⟨l, hl⟩ := Localisation.exists_lift f c (hf 0).1
    obtain ⟨t⟩ := triangle l hl
    have hb : IsHomologyBijective (R := (Localisation.obj X c).1) l :=
      isHomologyBijective_of_bijective_homologyModuleMap _ fun m ↦
        (Localisation.isHomologyLocalization_incl c m).bijective_comparison hl (hf m)
    exact hg.comp_isInvertibleEdge
      ((hb.isInvertibleEdge (X := Localisation.obj X c)).map (toAnimated k)) t

omit [Algebra ℚ k] in
/-- A cospan of animated algebras is modelled by one of semifree algebras. -/
theorem exists_model_cospan (hT : InfinityCat.IsEquivalence (toAnimated k))
    {C₁ C₂ C₀ : (animatedAlgebras k) _⦋0⦌} (a : SSet.Edge C₁ C₀) (b : SSet.Edge C₂ C₀) :
    ∃ (X Y Z : (semifreeAlgebras k).Obj) (f : X.1 ⟶ Z.1) (g : Y.1 ⟶ Z.1)
      (w₁ : SSet.Edge ((toAnimated k).app _ (dgVertex X)) C₁)
      (w₂ : SSet.Edge ((toAnimated k).app _ (dgVertex Y)) C₂)
      (w₀ : SSet.Edge ((toAnimated k).app _ (dgVertex Z)) C₀),
      InfinityCat.IsInvertibleEdge w₁ ∧ InfinityCat.IsInvertibleEdge w₂ ∧
        InfinityCat.IsInvertibleEdge w₀ ∧
        edgeClass ((dgEdge f).map (toAnimated k)) ≫ edgeClass w₀ = edgeClass w₁ ≫ edgeClass a ∧
        edgeClass ((dgEdge g).map (toAnimated k)) ≫ edgeClass w₀ =
          edgeClass w₂ ≫ edgeClass b := by
  obtain ⟨G, ε, hε, hnat⟩ := animatedAlgebras.exists_edge_toAnimated hT
  have key : ∀ {x y z : (DGAlgebra k) _⦋0⦌} (ea : SSet.Edge x z) (eb : SSet.Edge y z)
      (w₁ : SSet.Edge ((toAnimated k).app _ x) C₁) (w₂ : SSet.Edge ((toAnimated k).app _ y) C₂)
      (w₀ : SSet.Edge ((toAnimated k).app _ z) C₀), InfinityCat.IsInvertibleEdge w₁ →
      InfinityCat.IsInvertibleEdge w₂ → InfinityCat.IsInvertibleEdge w₀ →
      edgeClass (ea.map (toAnimated k)) ≫ edgeClass w₀ = edgeClass w₁ ≫ edgeClass a →
      edgeClass (eb.map (toAnimated k)) ≫ edgeClass w₀ = edgeClass w₂ ≫ edgeClass b →
      ∃ (X Y Z : (semifreeAlgebras k).Obj) (f : X.1 ⟶ Z.1) (g : Y.1 ⟶ Z.1)
        (w₁ : SSet.Edge ((toAnimated k).app _ (dgVertex X)) C₁)
        (w₂ : SSet.Edge ((toAnimated k).app _ (dgVertex Y)) C₂)
        (w₀ : SSet.Edge ((toAnimated k).app _ (dgVertex Z)) C₀),
        InfinityCat.IsInvertibleEdge w₁ ∧ InfinityCat.IsInvertibleEdge w₂ ∧
          InfinityCat.IsInvertibleEdge w₀ ∧
          edgeClass ((dgEdge f).map (toAnimated k)) ≫ edgeClass w₀ = edgeClass w₁ ≫ edgeClass a ∧
          edgeClass ((dgEdge g).map (toAnimated k)) ≫ edgeClass w₀ =
            edgeClass w₂ ≫ edgeClass b := by
    intro x y z ea eb w₁ w₂ w₀ h₁ h₂ h₀ hea heb
    obtain ⟨X, rfl⟩ : ∃ X, dgVertex X = x := ⟨_, (CoherentNerve.eq_vertexOf_obj x).symm⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, dgVertex Y = y := ⟨_, (CoherentNerve.eq_vertexOf_obj y).symm⟩
    obtain ⟨Z, rfl⟩ : ∃ Z, dgVertex Z = z := ⟨_, (CoherentNerve.eq_vertexOf_obj z).symm⟩
    obtain ⟨f, hf⟩ := exists_algebraEdge_eq ea
    obtain rfl : dgEdge f = ea := SSet.Edge.ext hf
    obtain ⟨g, hg⟩ := exists_algebraEdge_eq eb
    obtain rfl : dgEdge g = eb := SSet.Edge.ext hg
    exact ⟨X, Y, Z, f, g, w₁, w₂, w₀, h₁, h₂, h₀, hea, heb⟩
  exact key (a.map G) (b.map G) (ε C₁) (ε C₂) (ε C₀) (hε _) (hε _) (hε _) (hnat a) (hnat b)

omit [Algebra ℚ k] in
/-- The classes of the edges of maps compose. -/
theorem edgeClass_dgEdge_comp (p : X.1 ⟶ Y.1) (q : Y.1 ⟶ Z.1) :
    edgeClass ((dgEdge p).map (toAnimated k)) ≫ edgeClass ((dgEdge q).map (toAnimated k)) =
      edgeClass ((dgEdge (p ≫ q)).map (toAnimated k)) :=
  have := animatedAlgebras.quasicategory k
  (TwoCells.nonempty_compStruct_iff _ _ _).1
    ((nonempty_compStruct_dgEdge p q).map fun t ↦ t.map (toAnimated k))

/-- A cycle whose component has invertible complement along an invertible edge has invertible
complement. -/
theorem isUnit_one_sub_zeroCycleClass {C : (animatedAlgebras k) _⦋0⦌}
    {w : SSet.Edge ((toAnimated k).app _ (dgVertex X)) C} (hw : InfinityCat.IsInvertibleEdge w)
    (s : X.1.zeroCycles)
    (h : IsUnit (1 - (edgeMap (animatedAlgebras.piZero k) w).hom (animatedClass X s))) :
    IsUnit (CommDGAlgCat.zeroCycleClass X.1 (1 - s)) := by
  have := animatedAlgebras.quasicategory k
  rw [← isUnit_animatedClass_iff, map_sub, map_one]
  refine isUnit_of_isUnit_edgeMap hw ?_
  rw [map_sub, map_one]
  exact h

/-- **Animated algebras glue along common localisations.** -/
theorem hasGluedAlgebras_piZero (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    HasGluedAlgebras (animatedAlgebras.piZero k) := by
  have := animatedAlgebras.quasicategory k
  intro C₁ C₂ C₀ a b u₁ u₂ hu₁ hu₂ hab ha hb
  obtain ⟨X, Y, Z, f, g, w₁, w₂, w₀, hw₁, hw₂, hw₀, hwf, hwg⟩ := exists_model_cospan hT a b
  have := isIso_edgeMap (animatedAlgebras.piZero k) hw₁
  have := isIso_edgeMap (animatedAlgebras.piZero k) hw₂
  have := isIso_edgeMap (animatedAlgebras.piZero k) hw₀
  obtain ⟨t₁, ht₁⟩ :=
    (ConcreteCategory.bijective_of_isIso (edgeMap (animatedAlgebras.piZero k) w₁)).2 (1 - u₁)
  obtain ⟨c, rfl⟩ := animatedClass_surjective X t₁
  obtain ⟨t₂, ht₂⟩ :=
    (ConcreteCategory.bijective_of_isIso (edgeMap (animatedAlgebras.piZero k) w₂)).2 u₂
  obtain ⟨d, rfl⟩ := animatedClass_surjective Y t₂
  have hf := (isLocalisationAt_toAnimated_iff hT f c).1
    (IsLocalisationAt.of_square hw₁ hw₀ (by rwa [ht₁]) hwf)
  have hg := (isLocalisationAt_toAnimated_iff hT g d).1
    (IsLocalisationAt.of_square hw₂ hw₀ (by rwa [ht₂]) hwg)
  have hsum : CommDGAlgCat.zeroCycleClass Z.1
      (CommDGAlgCat.zeroCyclesMap f c + CommDGAlgCat.zeroCyclesMap g d) = 1 := by
    have hf' := edgeMap_edgeMap_congr (π := animatedAlgebras.piZero k) hwf (animatedClass X c)
    have hg' := edgeMap_edgeMap_congr (π := animatedAlgebras.piZero k) hwg (animatedClass Y d)
    rw [← map_one (CommDGAlgCat.zeroCycleClass Z.1), ← animatedClass_eq_iff]
    refine (ConcreteCategory.bijective_of_isIso
      (edgeMap (animatedAlgebras.piZero k) w₀)).1 ?_
    change (edgeMap (animatedAlgebras.piZero k) w₀).hom _ =
      (edgeMap (animatedAlgebras.piZero k) w₀).hom _
    rw [map_add, map_add, map_one, map_one, ← edgeMap_animatedClass, ← edgeMap_animatedClass,
      hf', hg', ht₁, ht₂, map_sub, map_one, hab, sub_add_cancel]
  obtain ⟨R, X', j, u, p, q, ρ, hju, hpq, hj, hρ, hp, hq⟩ := exists_gluedModel f g c d hf hg hsum
    (isUnit_one_sub_zeroCycleClass hw₁ c (by rw [ht₁, sub_sub_cancel]; exact hu₁))
    (isUnit_one_sub_zeroCycleClass hw₂ d (by rwa [ht₂]))
  have hJU : edgeClass ((dgEdge j).map (toAnimated k)) ≫ edgeClass ((dgEdge u).map (toAnimated k)) =
      edgeClass ((dgEdge f).map (toAnimated k)) := by rw [edgeClass_dgEdge_comp, hju]
  have hPQ : edgeClass ((dgEdge p).map (toAnimated k)) ≫ edgeClass ((dgEdge u).map (toAnimated k)) =
      edgeClass ((dgEdge q).map (toAnimated k)) ≫ edgeClass ((dgEdge g).map (toAnimated k)) := by
    rw [edgeClass_dgEdge_comp, edgeClass_dgEdge_comp, hpq]
  have hJ : InfinityCat.IsInvertibleEdge ((dgEdge j).map (toAnimated k)) :=
    hj.isInvertibleEdge.map (toAnimated k)
  obtain ⟨r, e, hr, he⟩ := exists_cospanLift_of_models hJ
    hw₁ hw₂ hJU hPQ hwf hwg ((isLocalisationAt_toAnimated_iff hT p ρ).2 hp)
    (by
      rw [← map_one (animatedClass R), ← map_sub]
      exact (isLocalisationAt_toAnimated_iff hT q (1 - ρ)).2 hq)
    (s := animatedClass X (1 - c))
    (by rw [edgeMap_animatedClass, edgeMap_animatedClass, (animatedClass_eq_iff X').2 hρ])
    (by rwa [map_sub, map_one, map_sub, map_one, ht₁, sub_sub_cancel])
  exact ⟨_, r, e, hr, he⟩

end DerivedGeometry

end
