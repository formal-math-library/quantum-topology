import Canon.Lemmas.DerivedGeometry.SmoothDescent.DetectedSections
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.ArrowsToSection
import Canon.Lemmas.InfinityCat.StableSections.SectionCylinders
import Canon.Lemmas.InfinityCat.TruncationTransport

/-!
# Truncations of sections detected at some vertices

Let `p : X ⟶ S` be a coCartesian fibration with t-structures on its fibres, and `D` an
infinity-category over `S` with a vertex `y₀` that has edges to vertices which detect sections of
left fibrations.  If the transports along these edges are exact and respect both parts, each
coCartesian section over `D` has an arrow from another one that is a truncation at these vertices.
Nothing is asked of the transports to other vertices, where the arrow need not be a truncation.

The truncation at `y₀` is a vertex of the left fibration of arrows to the section.  The vertices to
which it has edges are coreflections at the vertices that detect sections, and so have contractible
fibres there.

## Main results

* `DerivedGeometry.exists_coreflection_of_detectsSections`: coreflections of sections.
* `DerivedGeometry.exists_truncation_of_detectsSections`: truncations of sections.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat hiding const_app_vertex
open InfinityCat.MarkedPair SatakeTheory.Tori

noncomputable section

namespace DerivedGeometry

variable {X S D L : SSet.{u}} {p : X ⟶ S} {x : D ⟶ X} {P : Set (X _⦋0⦌)}

/-- Coreflections to one object form a contractible space. -/
theorem exists_extension_coreflections [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P) {n : ℕ} {z : X _⦋0⦌}
    (h : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (hhp : h ≫ p = SSet.const (p.app _ z))
    (h₁ : ι₁ ≫ h = SSet.const z)
    (hc : ∀ a : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌,
      IsFibreCoreflection p P (lift (SSet.const a) (𝟙 Δ[1]) ≫ h)) :
    ∃ H : Δ[n + 1] ⊗ Δ[1] ⟶ X, ∂Δ[n + 1].ι ▷ Δ[1] ≫ H = h ∧ H ≫ p = SSet.const (p.app _ z) ∧
      ι₁ ≫ H = SSet.const z ∧
        ∀ e : (Δ[n + 1] : SSet.{u}) _⦋1⦌, IsCoCartesianEdge p ((ι₀ ≫ H).app _ e) := by
  have := hp.1
  have hA (b : (Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    simp [boundary_obj_eq_univ]
  obtain ⟨H, hHA, hH₁, hHp, -⟩ := hp.exists_coreflection_extension hP ∂Δ[n + 1] hA (SSet.const z) h
    (by simp only [hhp, const_comp, comp_const]) (by rw [h₁, comp_const])
    (fun a => by
      have := (hc a).start_mem
      rwa [app_endSimplex_of_component] at this)
    fun m b _ _ => hc _
  refine ⟨H, hHA, by simp only [hHp, const_comp, comp_const], hH₁, fun e => ?_⟩
  let G : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ H
  have hG := hp.isInvertibleEdge_coreflection_start hP G (x := z)
    (by rw [ι₁_comp_assoc, hH₁, comp_const])
    fun i => by
      let a := (SSet.yonedaEquiv.symm e : (Δ[1] : SSet.{u}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm i)
      refine (congrArg (IsFibreCoreflection p P) ?_).mpr (hc ⟨a, hA a⟩)
      rw [← hHA]
      simp only [squareSide, G, lift_whiskerRight_assoc, const_comp]
      rfl
  refine (congrArg (IsCoCartesianEdge p) ?_).mp
    (isCoCartesianEdge_of_invStruct p hG.nonempty_invStruct)
  rw [ι₀_comp_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The arrow of a vertex. -/
def arrowComponent (v : (arrowsToSection p x) _⦋0⦌) : Δ[1] ⟶ X :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
    arrowsToSection.homotopy (SSet.const v : Δ[0] ⟶ arrowsToSection p x)

/-- The arrows of the vertices are the components of the homotopy. -/
theorem lift_const_homotopy (m : L ⟶ arrowsToSection p x) (a : L _⦋0⦌) :
    lift (SSet.const a) (𝟙 Δ[1]) ≫ arrowsToSection.homotopy m = arrowComponent (m.app _ a) := by
  rw [arrowComponent, ← const_comp, arrowsToSection.homotopy_comp, lift_whiskerRight_assoc,
    const_comp, const_app_vertex]

open arrowsToSection

/-- Coreflections among the arrows to a section have contractible fibres. -/
theorem trivialFibrations_fibre_coreflections [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    {Q : Set ((arrowsToSection p x) _⦋0⦌)} {y : D _⦋0⦌} (hQ : ∃ v ∈ Q, (proj p x).app _ v = y)
    (h : ∀ v ∈ Q, (proj p x).app _ v = y → IsFibreCoreflection p P (arrowComponent v)) :
    SSet.trivialFibrations (toUnit
      (fibre ((InfinityCat.fullSubcomplex _ Q).ι ≫ proj p x) y : SSet.{u})) := by
  rw [SSet.trivialFibrations, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  let W := InfinityCat.fullSubcomplex (arrowsToSection p x) Q
  let r : (∂Δ[n] : SSet.{u}) ⟶ W := a ≫ (fibre (W.ι ≫ proj p x) y).ι
  have hr : (r ≫ W.ι) ≫ proj p x = SSet.const y := by
    rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const]
  suffices h' : ∃ w : Δ[n] ⟶ arrowsToSection p x, ∂Δ[n].ι ≫ w = r ≫ W.ι ∧
      w ≫ proj p x = SSet.const y ∧ ∀ z, w.app _ z ∈ Q by
    obtain ⟨w, hw, hwp, hwQ⟩ := h'
    exact ⟨⟨⟨Subcomplex.lift (Subcomplex.lift w (range_le_fullSubcomplex w hwQ))
      (range_le_fibre _ _ _ (by rw [Subcomplex.lift_ι_assoc, hwp])),
      (cancel_mono (fibre _ y).ι).1 ((cancel_mono W.ι).1 (by
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, hw])),
      toUnit_unique _ _⟩⟩⟩
  clear_value r
  match n, r, hr with
  | 0, r, _ =>
    obtain ⟨v, hv, hvy⟩ := hQ
    exact ⟨SSet.const v, SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
      (z.2 fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim,
      (const_comp _ _).trans (congrArg SSet.const hvy), fun z => by rwa [const_app_vertex]⟩
  | n + 1, r, hr =>
    have hrQ (c) : (r.app _ c).1 ∈ Q := (vertex_mem_fullSubcomplex_iff _).1 (r.app _ c).2
    have hry (c) : (proj p x).app _ (r.app _ c).1 = y :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) c).trans (const_app_vertex _ _)
    obtain ⟨H, hH, hHp, hH₁, hH₀⟩ := exists_extension_coreflections hp hP (z := x.app _ y)
      (homotopy (r ≫ W.ι))
      (by rw [homotopy_comp_proj, hr]; simp [const_comp, comp_const])
      (by rw [ι₁_homotopy, hr, const_comp])
      fun c => by
        rw [lift_const_homotopy]
        exact h _ (hrQ c) (hry c)
    obtain ⟨w, hw, hwH⟩ := exists_lift (p := p) (x := x) (SSet.const y) H
      (by rw [hHp]; simp [const_comp, comp_const]) (by rw [hH₁, const_comp]) hH₀
    have hwr : ∂Δ[n + 1].ι ≫ w = r ≫ W.ι := arrowsToSection.hom_ext
      (by rw [Category.assoc, hw, comp_const, hr]) (by rw [homotopy_comp, hwH, hH])
    refine ⟨w, hwr, hw, fun c => ?_⟩
    have hc : c ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
      exact Set.mem_univ _
    exact (congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ arrowsToSection p x => f.app _ ⟨c, hc⟩ ∈ Q)
      hwr).mpr (hrQ ⟨c, hc⟩)

/-- **Coreflections of the values of a section extend from one vertex** when their transports to
vertices that detect sections are coreflections.  There the values of the extension have all the
properties `B` of these transports. -/
theorem exists_coreflection_of_detectsSections [Quasicategory X] [Quasicategory S] [Quasicategory D]
    (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (hx : ∀ e : D _⦋1⦌, IsCoCartesianEdge p (x.app _ e)) {T : Set (D _⦋0⦌)}
    (hT : DetectsSections T) {y₀ : D _⦋0⦌} (hy₀ : ∀ y ∈ T, Nonempty (Edge y₀ y)) {η : Δ[1] ⟶ X}
    (hη : η ≫ p = SSet.const (p.app _ (x.app _ y₀)))
    (hη₁ : η.app _ (stdSimplex.obj₀Equiv.symm 1) = x.app _ y₀) {B : (Δ[1] ⟶ X) → Prop}
    (hB : ∀ θ, B θ → IsFibreCoreflection p P θ)
    (h : ∀ y ∈ T, ∀ (a : Edge y₀ y) (Φ : Δ[1] ⊗ Δ[1] ⟶ X),
      Φ ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (a.map (x ≫ p)).edge →
      IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop Φ 0)) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop Φ 1)) → squareSide Φ 0 = η →
      B (squareSide Φ 1)) :
    ∃ H : D ⊗ Δ[1] ⟶ X, H ≫ p = fst _ _ ≫ x ≫ p ∧ ι₁ ≫ H = x ∧
      (∀ e : D _⦋1⦌, IsCoCartesianEdge p ((ι₀ ≫ H).app _ e)) ∧
      ∀ y ∈ T, B (lift (SSet.const y) (𝟙 Δ[1]) ≫ H) := by
  have := hp.1
  have hW := leftFibrations_proj hp hx
  have : InnerFibration (proj p x) := hW.innerFibration
  have : Quasicategory (arrowsToSection p x) := quasicategory_of_innerFibration (proj p x)
  have := SSet.quasicategory₂_truncation (E := arrowsToSection p x)
  obtain ⟨m₀, hm₀, hm₀η⟩ := exists_lift (p := p) (x := x) (SSet.const y₀ : Δ[0] ⟶ D) (snd _ _ ≫ η)
    (by simp [hη, comp_const, const_comp])
    (by rw [ι₁_snd_assoc, const_comp, const_comp, hη₁])
    fun e => by
      rw [ι₀_snd_assoc, const_comp, InfinityCat.const_app_edge]
      exact isCoCartesianEdge_of_invStruct p
        ⟨(Edge.InvStruct.invStructId _).ofEq (Edge.id_edge _)⟩
  let v₀ := SSet.yonedaEquiv m₀
  have hv : (SSet.const v₀ : Δ[0] ⟶ arrowsToSection p x) = m₀ := SSet.yonedaEquiv.injective
    (yonedaEquiv_const _)
  have hv₀ : arrowComponent v₀ = η := by
    rw [arrowComponent, hv, hm₀η, lift_snd_assoc, Category.id_comp]
  have hv₀y : (proj p x).app _ v₀ = y₀ := by
    rw [← SSet.yonedaEquiv_comp, hm₀, yonedaEquiv_const]
  let Q : Set ((arrowsToSection p x) _⦋0⦌) := {v | Nonempty (Edge v₀ v)}
  have hQ (v w : (arrowsToSection p x) _⦋0⦌) (e : Edge v w) : v ∈ Q → w ∈ Q := fun ⟨d⟩ =>
    ⟨Edge.ofTruncated (d.toTruncated.comp e.toTruncated)⟩
  have hcor : ∀ y ∈ T, ∀ v ∈ Q, (proj p x).app _ v = y → B (arrowComponent v) := by
    rintro _ hy v ⟨e⟩ rfl
    let m : Δ[1] ⟶ arrowsToSection p x := SSet.yonedaEquiv.symm e.edge
    have hm : m ≫ proj p x = SSet.yonedaEquiv.symm (e.map (proj p x)).edge :=
      yonedaEquiv_symm_comp _ _
    have hside (i : Fin 2) : squareSide (homotopy m) i =
        arrowComponent (m.app _ (stdSimplex.obj₀Equiv.symm i)) := lift_const_homotopy _ _
    have h' := h _ hy ((e.map (proj p x)).ofEq hv₀y rfl) (homotopy m) (by
      rw [homotopy_comp_proj, hm]
      exact congrArg (fst _ _ ≫ ·) (yonedaEquiv_symm_comp _ _)) ?_ ?_ ?_
    · rw [hside, Edge.yonedaEquiv_symm_app_one] at h'
      exact h'
    · rw [squareTop, SSet.yonedaEquiv_comp]
      exact isCoCartesianEdge_homotopy m (SSet.yonedaEquiv (𝟙 _))
    · have h₁ : squareTop (homotopy m) 1 = (m ≫ proj p x) ≫ x := ι₁_homotopy m
      rw [h₁, SSet.yonedaEquiv_comp]
      exact hx _
    · rw [hside, Edge.yonedaEquiv_symm_app_zero, hv₀]
  obtain ⟨s, hs⟩ := (hT (Over.mk ((InfinityCat.fullSubcomplex _ Q).ι ≫ proj p x))
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_fullSubcomplex_ι _ hQ) hW)
    fun y hy => trivialFibrations_fibre_coreflections hp hP (by
      obtain ⟨a⟩ := hy₀ y hy
      obtain ⟨w, d, hw, -⟩ := SSet.leftFibrations.exists_edge_lift hW v₀ (a.ofEq hv₀y.symm rfl)
      exact ⟨w, ⟨d⟩, hw⟩) fun v hv hvy => hB _ (hcor y hy v hv hvy)).exists_section
  have hs' : (s ≫ (InfinityCat.fullSubcomplex _ Q).ι) ≫ proj p x = 𝟙 D := hs
  refine ⟨homotopy (s ≫ (InfinityCat.fullSubcomplex _ Q).ι), ?_, ?_, isCoCartesianEdge_homotopy _,
    fun y hy => ?_⟩
  · rw [homotopy_comp_proj, hs', Category.id_comp]
  · rw [ι₁_homotopy, hs', Category.id_comp]
  · rw [lift_const_homotopy]
    exact hcor y hy _ ((vertex_mem_fullSubcomplex_iff _).1 (s.app _ y).2)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs' (op ⦋0⦌)) y)

/-- **Truncations of the values of a section extend from one vertex** when the transports to
vertices that detect sections respect them. -/
theorem exists_truncation_of_detectsSections [Quasicategory X] [Quasicategory S] [Quasicategory D]
    {v : D ⟶ S} {Q : Set (X _⦋0⦌)} (hp : IsCoCartesianFibration p)
    (ht : ∀ s, IsTStructure (fibre p s : SSet.{u}) (fibreMembers p P s) (fibreMembers p Q s))
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor p f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧ ∀ v,
      IsZeroVertex (fibre p s : SSet.{u}) v → IsZeroVertex (fibre p t : SSet.{u}) (F.app _ v))
    {T : Set (D _⦋0⦌)} (hT : DetectsSections T) {y₀ : D _⦋0⦌} (hy₀ : ∀ y ∈ T, Nonempty (Edge y₀ y))
    (hQ : ∀ y ∈ T, ∀ (a : Edge y₀ y) (e : X _⦋1⦌), IsCoCartesianEdge p e →
      p.app _ e = v.app _ a.edge → X.δ 1 e ∈ Q → X.δ 0 e ∈ Q) (x : (sectionsOver p v) _⦋0⦌) :
    ∃ ε : Δ[1] ⟶ sectionsOver p v, ε.app _ (stdSimplex.obj₀Equiv.symm 1) = x ∧
      ∀ y ∈ T, IsTruncationArrow (fibreMembers p P _) (fibreMembers p Q _)
        (ε ≫ sectionsOverValue p v y) := by
  let x' : D ⟶ X := sectionsAt.value p _ _ x
  have hx' : x' ≫ p = v := (sectionsAt.value_comp x).trans (baseAt_fst v)
  obtain ⟨η, hη, hη₁⟩ := (ht (v.app _ y₀)).exists_isTruncationArrow
    ((sectionsOverValue p v y₀).app _ x)
  have hv (y : D _⦋0⦌) : p.app _ (x'.app _ y) = v.app _ y := by
    rw [← hx']
    rfl
  obtain ⟨H, hHp, hH₁, hH₀, hH⟩ := exists_coreflection_of_detectsSections hp hP
    (sectionsAt.isCoCartesianEdge_value x) hT hy₀ (η := η ≫ (fibre p _).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, hv])
    (by rw [NatTrans.comp_app_apply, hη₁]; exact sectionsOverValue_app_val y₀ x)
    (B := fun θ => ∃ s, ∃ η' : Δ[1] ⟶ (fibre p s : SSet.{u}),
      IsTruncationArrow (fibreMembers p P s) (fibreMembers p Q s) η' ∧ θ = η' ≫ (fibre p s).ι)
    (by
      rintro _ ⟨s, η', hη', rfl⟩
      exact hη'.isFibreCoreflection (ht s))
    fun y hy a Φ hΦ hΦ₀ hΦ₁ hΦη => by
      obtain ⟨η', hη', e⟩ := hp.exists_isTruncationArrow_transport (a.map v) (ht _) (ht _)
        (hF (a.map v)) (fun e he _ => hP e he) (fun e he hef => hQ y hy a e he hef) Φ
        (hΦ.trans (congrArg (fun w : D ⟶ S => fst _ _ ≫ SSet.yonedaEquiv.symm (a.map w).edge) hx'))
        hΦ₀ hΦ₁ hη hΦη
      exact ⟨_, η', hη', e⟩
  obtain ⟨N, hN⟩ := exists_section_of_value (ι₀ ≫ H)
    (by rw [Category.assoc, hHp, ι₀_fst_assoc, hx']) hH₀
  obtain ⟨e, he⟩ := exists_edge_of_cylinder H (by rw [hHp, hx']) hN.symm hH₁
  refine ⟨SSet.yonedaEquiv.symm e.edge, Edge.yonedaEquiv_symm_app_one e, fun y hy => ?_⟩
  obtain ⟨s, η', hη', h⟩ := hH y hy
  have key : (SSet.yonedaEquiv.symm e.edge ≫ sectionsOverValue p v y) ≫ (fibre p _).ι =
      η' ≫ (fibre p s).ι := by
    rw [← h, ← he]
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (sectionsOverValue_app_edge e y))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  obtain rfl : s = v.app _ y := by
    have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ X => (f ≫ p).app _
      (stdSimplex.obj₀Equiv.symm 0)) key
    simp only [Category.assoc, fibre_ι_comp, comp_const, SSet.const_app_vertex] at h₁
    exact h₁.symm
  rwa [(cancel_mono _).1 key]

end DerivedGeometry
