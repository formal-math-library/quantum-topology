import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.PerfectStacks.CospanGluing
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre

/-!
# Affineness is local for basic open covers

Let `X` be left fibred over an infinity-category of algebras in which localisations exist, maps
into representables and into `X` descend along basic covers, and two algebras with a common
localisation are localisations of one algebra.  If functions on `X` generate the unit ideal and
the locus of invertibility of each has an initial point, then `X` has one: a prestack with
descent that is locally affine over an affine is affine.

## Main definitions and results

* `DerivedGeometry.HasGluedAlgebras`: algebras glue along a common localisation.
* `DerivedGeometry.HasBasicDescent.fullSubcomplex`: loci of functions inherit descent.
* `DerivedGeometry.exists_isStronglyInitial_of_two_loci`: two loci.
* `DerivedGeometry.exists_isStronglyInitial_of_loci`: finitely many loci.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- Two algebras with a common localisation, `C₁` at the complement of an invertible `u₁` and
`C₂` at `u₂` with invertible complement, are the localisations of one algebra. -/
def HasGluedAlgebras : Prop :=
  ∀ (C₁ C₂ C₀ : B _⦋0⦌) (a : SSet.Edge C₁ C₀) (b : SSet.Edge C₂ C₀)
    (u₁ : pointRing π (𝟙 B) C₁) (u₂ : pointRing π (𝟙 B) C₂), IsUnit u₁ → IsUnit (1 - u₂) →
    (edgeMap π a).hom u₁ = (edgeMap π b).hom u₂ → IsLocalisationAt π a (1 - u₁) →
    IsLocalisationAt π b u₂ →
      ∃ (b₀ : B _⦋0⦌) (r : ∀ c : (slice b₀) _⦋0⦌, pointRing π (sliceEnd b₀) c)
        (c : CospanLift (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge)
          (sliceEnd b₀)),
        IsNaturalElement π (sliceEnd b₀) r ∧
          c.IsInitialIn (unitLocus π (sliceEnd b₀) r)
            (unitLocus π (sliceEnd b₀) fun x ↦ 1 - r x)

variable {π}

/-- An element that is invertible in the localisations at generators of the unit ideal is
invertible. -/
theorem isUnit_of_localisations {s : B _⦋0⦌} {n : ℕ} {f : Fin n → pointRing π (𝟙 B) s}
    (hf : Ideal.span (Set.range f) = ⊤) (a : pointRing π (𝟙 B) s)
    (h : ∀ j, ∃ (t : B _⦋0⦌) (e : SSet.Edge s t), IsLocalisationAt π e (f j) ∧
      IsUnit ((edgeMap π e).hom a)) : IsUnit a := by
  by_contra ha
  obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits ha
  obtain ⟨j, hj⟩ : ∃ j, f j ∉ m := by
    by_contra hall
    refine hm.ne_top (top_le_iff.1 (hf ▸ Ideal.span_le.2 ?_))
    rintro _ ⟨j, rfl⟩
    exact not_not.1 fun hj ↦ hall ⟨j, hj⟩
  obtain ⟨t, e, he, hu⟩ := h j
  let : Field ((pointRing π (𝟙 B) s) ⧸ m) := Ideal.Quotient.field m
  let q : pointRing π (𝟙 B) s ⟶ CommAlgCat.of k ((pointRing π (𝟙 B) s) ⧸ m) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  obtain ⟨g, hg, -⟩ := he.existsUnique _ q
    (isUnit_iff_ne_zero.2 fun h0 ↦ hj (Ideal.Quotient.eq_zero_iff_mem.1 h0))
  have hqa : IsUnit (q.hom a) := by
    rw [← hg]
    exact hu.map g.hom
  exact (isUnit_iff_ne_zero.1 hqa) (Ideal.Quotient.eq_zero_iff_mem.2 ham)

/-- A strongly initial vertex of a full simplicial subset is one of the corresponding full
simplicial subset of a bigger one. -/
theorem isStronglyInitial_fullSubcomplex_of_subset {P Q : Set (X _⦋0⦌)} (hQP : Q ⊆ P)
    {R : Set ((fullSubcomplex X P : SSet.{u + 1}) _⦋0⦌)} (hR : ∀ z, z ∈ R ↔ z.1 ∈ Q)
    {x : (fullSubcomplex X Q : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x) :
    ∃ y : (fullSubcomplex (fullSubcomplex X P : SSet.{u + 1}) R : SSet.{u + 1}) _⦋0⦌,
      y.1.1 = x.1 ∧ IsStronglyInitial y := by
  have hxQ := (vertex_mem_fullSubcomplex_iff _).1 x.2
  refine ⟨⟨⟨x.1, (vertex_mem_fullSubcomplex_iff _).2 (hQP hxQ)⟩,
    (vertex_mem_fullSubcomplex_iff _).2 ((hR _).2 hxQ)⟩, rfl, fun n σ hσ ↦ ?_⟩
  let ι₂ := (fullSubcomplex (fullSubcomplex X P : SSet.{u + 1}) R).ι ≫ (fullSubcomplex X P).ι
  have hmem : ∀ b, (σ ≫ ι₂).app _ b ∈ Q := fun b ↦
    (hR _).1 ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ b).2)
  obtain ⟨τ, hτ⟩ := hx n (SSet.Subcomplex.lift (σ ≫ ι₂) (range_le_fullSubcomplex _ hmem))
    (Subtype.ext (congrArg (fun z ↦ z.1.1) hσ))
  let τ' : Δ[n + 1] ⟶ (fullSubcomplex X P : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (τ ≫ (fullSubcomplex X Q).ι) (range_le_fullSubcomplex _ fun b ↦
      hQP ((vertex_mem_fullSubcomplex_iff _).1 (τ.app _ b).2))
  refine ⟨SSet.Subcomplex.lift τ' (range_le_fullSubcomplex _ fun b ↦
    (hR _).2 ((vertex_mem_fullSubcomplex_iff _).1 (τ.app _ b).2)), ?_⟩
  rw [← cancel_mono (fullSubcomplex (fullSubcomplex X P : SSet.{u + 1}) R).ι,
    ← cancel_mono (fullSubcomplex X P).ι]
  simp only [τ', Category.assoc, SSet.Subcomplex.lift_ι]
  rw [reassoc_of% hτ, SSet.Subcomplex.lift_ι]

/-- The slice under a vertex has a strongly initial vertex. -/
theorem exists_isStronglyInitial_sliceVertices (π : B ⟶ nerve (CommAlgCat.{u} k))
    [SSet.Quasicategory B] (s : B _⦋0⦌) :
    ∃ c : (slice s) _⦋0⦌, IsStronglyInitial c := by
  have hπ := innerFibration_of_quasicategory_nerve π
  have hid : edgeMap π (SSet.Edge.id s) = 𝟙 _ := by
    have h : (SSet.Edge.id s).map (𝟙 B ≫ π) = SSet.Edge.id ((𝟙 B ≫ π).app _ s) :=
      SSet.Edge.ext (NatTrans.naturality_apply (𝟙 B ≫ π) (SimplexCategory.σ 0).op s)
    rw [edgeMap, pointMap, h]
    exact nerve.homEquiv_id _
  obtain ⟨c, hc, -, hinit⟩ := exists_isStronglyInitial_unitArrows π (SSet.Edge.id s)
    (isCoCartesianEdge_of_isInvertibleEdge hπ _
      ⟨(SSet.Edge.InvStruct.invStructId s).ofEq rfl⟩) 1
    (by rw [map_one]; exact isUnit_one)
    fun T g _ ↦ ⟨g, by
        change edgeMap π (SSet.Edge.id s) ≫ g = g
        rw [hid, Category.id_comp],
      fun f hf ↦ by rw [← hf, hid, Category.id_comp]⟩
  refine ⟨c, fun n σ hσ ↦ ?_⟩
  have hall : ∀ b : (slice s) _⦋0⦌, b ∈ unitArrows π ![(1 : pointRing π (𝟙 B) s)] := fun b ↦
    ⟨0, by
      change IsUnit ((edgeMap π (sliceEdge b)).hom 1)
      rw [map_one]
      exact isUnit_one⟩
  obtain ⟨τ, hτ⟩ := hinit n (SSet.Subcomplex.lift σ (range_le_fullSubcomplex _ fun b ↦ hall _))
    (Subtype.ext hσ)
  exact ⟨τ ≫ (fullSubcomplex _ _).ι, by rw [reassoc_of% hτ, SSet.Subcomplex.lift_ι]⟩

variable {p : X ⟶ B}

/-- A point lies in the locus of a function if its pushforwards along localisations at generators
of the unit ideal do. -/
theorem mem_unitLocus_of_localisations {g : ∀ x : X _⦋0⦌, pointRing π p x}
    (hg : IsNaturalElement π p g) {y : X _⦋0⦌} {s : B _⦋0⦌} (hy : p.app _ y = s) {n : ℕ}
    (f : Fin n → pointRing π (𝟙 B) s) (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ j, ∃ (y' : X _⦋0⦌) (e : SSet.Edge y y') (t : B _⦋0⦌) (e₀ : SSet.Edge s t),
      IsLocalisationAt π e₀ (f j) ∧ (e.map p).edge = e₀.edge ∧ y' ∈ unitLocus π p g) :
    y ∈ unitLocus π p g := by
  subst hy
  refine isUnit_of_localisations hf (g y) fun j ↦ ?_
  obtain ⟨y', e, t, e₀, he₀, hee, hmem⟩ := h j
  refine ⟨t, e₀, he₀, (isUnit_edgeMap_congr π (e.map p) e₀ hee _).1 ?_⟩
  have hx : IsUnit (g y') := hmem
  rw [← hg e] at hx
  exact hx

/-- **Loci inherit descent.** The locus of invertibility of a function on a prestack with
descent along basic covers has it. -/
theorem HasBasicDescent.fullSubcomplex [SSet.Quasicategory B] (hπ : HasLocalisations π)
    (hd : HasBasicDescent π p) {g : ∀ x : X _⦋0⦌, pointRing π p x}
    (hg : IsNaturalElement π p g) :
    HasBasicDescent π ((InfinityCat.fullSubcomplex X (unitLocus π p g)).ι ≫ p) := by
  intro s n f hf P Q i hi
  let G := InfinityCat.fullSubcomplex X (unitLocus π p g)
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv ↦ ?_
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension (hd s n f hf i hi) (u ≫ G.ι) (v ≫ G.ι)
    ((Category.assoc _ _ _).trans hu) ((Category.assoc _ _ _).trans hv)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G.ι) huv).trans (Category.assoc _ _ _)))
  have hrange : ∀ z, w.app _ z ∈ unitLocus π p g := by
    rintro ⟨c, z⟩
    let cz : (slice s ⊗ Q : SSet.{u + 1}) _⦋0⦌ := (c, z)
    have hpc : p.app _ (w.app _ cz) = (sliceEnd s).app _ c :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hw _) cz
    -- the images of the generators at the point
    let φ := (edgeMap π (sliceEdge c)).hom
    refine mem_unitLocus_of_localisations hg hpc (fun j ↦ φ (f j))
      (span_range_map φ.toRingHom hf) fun j ↦ ?_
    obtain ⟨t, e₀, he₀⟩ := hπ ((sliceEnd s).app _ c) (φ (f j))
    obtain ⟨e₁, he₁c, he₁⟩ := (leftFibrations_sliceEnd s).exists_lift_edge c e₀.edge e₀.src_eq
    let ε : SSet.Edge c ((slice s).δ 0 e₁) := SSet.Edge.mk e₁ he₁c rfl
    have hε : ((slice s).δ 0 e₁) ∈ unitArrows π f := by
      refine ⟨j, ?_⟩
      rw [← edgeMap_sliceEdge_comp π ε]
      change IsUnit ((edgeMap π (ε.map (sliceEnd s))).hom (φ (f j)))
      rw [isUnit_edgeMap_congr π (ε.map (sliceEnd s)) e₀ he₁]
      exact he₀.isUnit
    let cz' : (slice s ⊗ Q : SSet.{u + 1}) _⦋0⦌ := ((slice s).δ 0 e₁, z)
    let ee : (slice s ⊗ Q : SSet.{u + 1}) _⦋1⦌ := (e₁, Q.σ 0 z)
    let η : SSet.Edge cz cz' := SSet.Edge.mk ee
      (Prod.ext he₁c (SSet.δ_comp_σ_succ'_apply (by rfl) z))
      (Prod.ext rfl (SSet.δ_comp_σ_self'_apply (by rfl) z))
    refine ⟨_, η.map w, t, e₀, he₀,
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw _) ee).trans he₁, ?_⟩
    let z' : (InfinityCat.fullSubcomplex (slice s) (unitArrows π f) ⊗ Q : SSet.{u + 1}) _⦋0⦌ :=
      (⟨(slice s).δ 0 e₁, (vertex_mem_fullSubcomplex_iff _).2 hε⟩, z)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hwv (op ⦋0⦌)) z'
    rw [show w.app _ cz' = _ from h]
    exact (vertex_mem_fullSubcomplex_iff _).1 (v.app _ z').2
  refine ⟨SSet.Subcomplex.lift w (range_le_fullSubcomplex _ hrange), ?_, ?_, ?_⟩
  · change SSet.Subcomplex.lift w _ ≫ G.ι ≫ p = _
    rw [SSet.Subcomplex.lift_ι_assoc]
    exact hw
  · rw [← cancel_mono G.ι, Category.assoc, SSet.Subcomplex.lift_ι]
    exact hwu
  · rw [← cancel_mono G.ι, Category.assoc, SSet.Subcomplex.lift_ι]
    exact hwv

variable [SSet.Quasicategory B]

/-- **Two affine loci.** A prestack with descent on which the loci of invertibility of a function
and of its complement have initial points has an initial point. -/
theorem exists_isStronglyInitial_of_two_loci (hπ : HasLocalisations π)
    (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) (hglue : HasGluedAlgebras π)
    (hp : SSet.leftFibrations p) (hd : HasBasicDescent π p)
    {r : ∀ x : X _⦋0⦌, pointRing π p x} (hr : IsNaturalElement π p r)
    {w₁ : (fullSubcomplex X (unitLocus π p r) : SSet.{u + 1}) _⦋0⦌} (h₁ : IsStronglyInitial w₁)
    {w₂ : (fullSubcomplex X (unitLocus π p fun x ↦ 1 - r x) : SSet.{u + 1}) _⦋0⦌}
    (h₂ : IsStronglyInitial w₂) : ∃ x : X _⦋0⦌, IsStronglyInitial x := by
  have hc₁ : ∀ {a b : X _⦋0⦌}, SSet.Edge a b → a ∈ unitLocus π p r → b ∈ unitLocus π p r :=
    fun e ↦ hr.mem_unitLocus_of_edge e
  have hc₂ : ∀ {a b : X _⦋0⦌}, SSet.Edge a b → a ∈ (unitLocus π p fun x ↦ 1 - r x) →
      b ∈ unitLocus π p fun x ↦ 1 - r x := fun e ↦ IsNaturalElement.mem_unitLocus_of_edge hr.one_sub e
  obtain ⟨x₁, hx₁⟩ := w₁
  obtain ⟨x₂, hx₂⟩ := w₂
  rw [vertex_mem_fullSubcomplex_iff] at hx₁ hx₂
  -- the overlap, pushed from either side
  obtain ⟨y, e₁, hy, he₁, hyinit⟩ :=
    exists_isStronglyInitial_inter_unitLocus hπ hp hr.one_sub hc₁ (hx := hx₁) h₁
  obtain ⟨y', e₂, hy', he₂, hy'init⟩ :=
    exists_isStronglyInitial_inter_unitLocus hπ hp hr hc₂ (hx := hx₂) h₂
  let P₀ := unitLocus π p r ∩ unitLocus π p fun x ↦ 1 - r x
  let P₂ := unitLocus π p fun x ↦ 1 - r x
  let vy : (fullSubcomplex X P₀ : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
  have hy₀ : y' ∈ P₀ := hy'.symm
  let vy' : (fullSubcomplex X P₀ : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y', (vertex_mem_fullSubcomplex_iff _).2 hy₀⟩
  have hvy' : IsStronglyInitial vy' := by
    have := hy'init
    revert this
    generalize_proofs hP
    revert hP
    rw [Set.inter_comm]
    exact fun _ h ↦ h
  obtain ⟨m₀⟩ := hvy'.nonempty_edge vy
  let m : SSet.Edge y' y := m₀.map (fullSubcomplex X P₀).ι
  have hm : InfinityCat.IsInvertibleEdge m :=
    (hvy'.isInvertibleEdge hyinit m₀).map _
  let u₂ : (fullSubcomplex X P₂ : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x₂, (vertex_mem_fullSubcomplex_iff _).2 hx₂⟩
  let u₀ : (fullSubcomplex X P₂ : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy.2⟩
  let u₀' : (fullSubcomplex X P₂ : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y', (vertex_mem_fullSubcomplex_iff _).2 hy'.1⟩
  obtain ⟨b₀⟩ := (show IsStronglyInitial u₂ from h₂).nonempty_edge u₀
  let e₃ : SSet.Edge x₂ y := b₀.map (fullSubcomplex X P₂).ι
  have hsub : P₀ ⊆ P₂ := Set.inter_subset_right
  let incl : (fullSubcomplex X P₀ : SSet.{u + 1}) ⟶ (fullSubcomplex X P₂ : SSet.{u + 1}) :=
    SSet.Subcomplex.homOfLE fun _ _ hz v ↦ hsub (hz v)
  have hmem₂ : e₂.edge ∈ (fullSubcomplex X P₂).obj (op ⦋1⦌) := by
    have h₁ : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫
        SSet.yonedaEquiv.symm e₂.edge) ∈ P₂ := by
      rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e₂.src_eq]
    have h₀ : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫
        SSet.yonedaEquiv.symm e₂.edge) ∈ P₂ := by
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e₂.tgt_eq]
      exact hy'.1
    obtain ⟨t, ht⟩ := exists_lift_arm _ h₁ h₀
    have he : e₂.edge = (SSet.yonedaEquiv t).1 := by
      have h := congrArg SSet.yonedaEquiv ht
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      exact h.symm
    rw [he]
    exact (SSet.yonedaEquiv t).2
  obtain ⟨σ₀⟩ := (show IsStronglyInitial u₂ from h₂).nonempty_compStruct
    (SSet.Edge.mk (⟨e₂.edge, hmem₂⟩ : (fullSubcomplex X P₂ : SSet.{u + 1}) _⦋1⦌)
      (Subtype.ext e₂.src_eq) (Subtype.ext e₂.tgt_eq) : SSet.Edge u₂ u₀')
    (m₀.map incl) b₀
  have σ : SSet.Edge.CompStruct e₂ m e₃ :=
    SSet.Edge.CompStruct.mk (σ₀.simplex.1)
      (congrArg Subtype.val σ₀.d₂) (congrArg Subtype.val σ₀.d₀) (congrArg Subtype.val σ₀.d₁)
  have he₃ : IsLocalisationAt π (e₃.map p) (r x₂) :=
    he₂.comp_isInvertibleEdge (hm.map p) (σ.map p)
  -- the glued algebra
  obtain ⟨b, rV, c, hrV, hcV⟩ := hglue _ _ _ (e₁.map p) (e₃.map p) (r x₁) (r x₂) hx₁ hx₂
    ((hr e₁).trans (hr e₃).symm) he₁ he₃
  have hV := leftFibrations_sliceEnd b
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_sliceVertices π b
  let d : CospanLift (SSet.yonedaEquiv.symm (e₁.map p).edge)
      (SSet.yonedaEquiv.symm (e₃.map p).edge) p :=
    { arm₁ := SSet.yonedaEquiv.symm e₁.edge
      arm₂ := SSet.yonedaEquiv.symm e₃.edge
      fac₁ := SSet.yonedaEquiv_symm_comp _ _
      fac₂ := SSet.yonedaEquiv_symm_comp _ _
      ends := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, e₁.tgt_eq, e₃.tgt_eq] }
  have hs₁ : d.start₁ = x₁ := by
    rw [CospanLift.start₁, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e₁.src_eq]
  have hs₂ : d.start₂ = x₂ := by
    rw [CospanLift.start₂, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e₃.src_eq]
  have hs₀ : d.apex = y := by
    rw [CospanLift.apex, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e₁.tgt_eq]
  have congrInit : ∀ {P : Set (X _⦋0⦌)} {x x' : X _⦋0⦌} (hxx : x' = x)
      {hxP : x ∈ (fullSubcomplex X P).obj (op ⦋0⦌)}
      {hxP' : x' ∈ (fullSubcomplex X P).obj (op ⦋0⦌)},
      IsStronglyInitial (X := (fullSubcomplex X P : SSet.{u + 1})) ⟨x, hxP⟩ →
        IsStronglyInitial (X := (fullSubcomplex X P : SSet.{u + 1})) ⟨x', hxP'⟩ := by
    intro P x x' hxx hxP hxP' h
    subst hxx
    exact h
  have hd' : d.IsInitialIn (unitLocus π p r) (unitLocus π p fun x ↦ 1 - r x) :=
    { closed₁ := hc₁
      closed₂ := hc₂
      mem₁ := by rw [hs₁]; exact hx₁
      mem₂ := by rw [hs₂]; exact hx₂
      mem₀ := by rw [hs₀]; exact hy
      initial₁ := congrInit hs₁ h₁
      initial₂ := congrInit hs₂ h₂
      initial₀ := congrInit hs₀ hyinit }
  exact exists_isStronglyInitial_of_cospan hV hp c d hcV hd'
    (restricts_union_unitLocus hV (hrep b) hV hrV) (restricts_union_unitLocus hp hd hV hrV)
    (restricts_union_unitLocus hV (hrep b) hp hr) (restricts_union_unitLocus hp hd hp hr) hv

/-- **Finitely many affine loci.** A prestack with descent has an initial point when functions
with a combination equal to one have loci of invertibility with initial points. -/
theorem exists_isStronglyInitial_of_loci (hπ : HasLocalisations π)
    (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) (hglue : HasGluedAlgebras π) :
    ∀ (n : ℕ) {X : SSet.{u + 1}} (p : X ⟶ B), SSet.leftFibrations p → HasBasicDescent π p →
    ∀ (f c : Fin (n + 1) → ∀ x : X _⦋0⦌, pointRing π p x),
      (∀ i, IsNaturalElement π p (f i)) → (∀ i, IsNaturalElement π p (c i)) →
      (∀ x, ∑ i, c i x * f i x = 1) →
      (∀ i, ∃ w : (fullSubcomplex X (unitLocus π p (f i)) : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial w) →
      ∃ x : X _⦋0⦌, IsStronglyInitial x := by
  intro n
  induction n with
  | zero =>
    intro X p _ _ f c _ _ hsum haff
    obtain ⟨w, hw⟩ := haff 0
    have hall : ∀ x, x ∈ unitLocus π p (f 0) := fun x ↦ by
      have h := hsum x
      change ∑ i : Fin 1, c i x * f i x = 1 at h
      rw [Fin.sum_univ_one] at h
      exact IsUnit.of_mul_eq_one_right (c 0 x) h
    refine ⟨w.1, fun m σ hσ ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hw m (SSet.Subcomplex.lift σ (range_le_fullSubcomplex _ fun b ↦ hall _))
      (Subtype.ext hσ)
    exact ⟨τ ≫ (fullSubcomplex _ _).ι, by rw [reassoc_of% hτ, SSet.Subcomplex.lift_ι]⟩
  | succ n IH =>
    intro X p hp hd f c hf hc hsum haff
    let g : ∀ x : X _⦋0⦌, pointRing π p x := fun x ↦ ∑ i : Fin (n + 1), c i.castSucc x * f i.castSucc x
    have hg : IsNaturalElement π p g := fun e ↦ by
      simp only [g, map_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hc _ e, hf _ e]
    have hsub : ∀ x, 1 - g x = c (Fin.last (n + 1)) x * f (Fin.last (n + 1)) x := fun x ↦ by
      rw [← hsum x, Fin.sum_univ_castSucc]
      exact add_sub_cancel_left _ _
    -- the locus of the last function
    obtain ⟨⟨x₂, hx₂⟩, h₂⟩ := haff (Fin.last (n + 1))
    rw [vertex_mem_fullSubcomplex_iff] at hx₂
    obtain ⟨y, -, hy, -, hyinit⟩ := exists_isStronglyInitial_inter_unitLocus hπ hp
      (hc (Fin.last (n + 1))) (fun e ↦ IsNaturalElement.mem_unitLocus_of_edge (hf _) e) (hx := hx₂) h₂
    have hset : unitLocus π p (f (Fin.last (n + 1))) ∩ unitLocus π p (c (Fin.last (n + 1))) =
        unitLocus π p fun x ↦ 1 - g x := Set.ext fun x ↦ by
      change IsUnit _ ∧ IsUnit _ ↔ IsUnit (1 - g x)
      rw [hsub x, IsUnit.mul_iff, and_comm]
    obtain ⟨w₂, hw₂⟩ : ∃ w : (fullSubcomplex X (unitLocus π p fun x ↦ 1 - g x) :
        SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w := by
      rw [← hset]
      exact ⟨_, hyinit⟩
    -- the union of the others
    let X' : SSet.{u + 1} := fullSubcomplex X (unitLocus π p g)
    let p' : X' ⟶ B := (fullSubcomplex X (unitLocus π p g)).ι ≫ p
    have hp' : SSet.leftFibrations p' := MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (InfinityCat.LeftLocalization.leftFibrations_fullSubcomplex_ι _
        fun e ↦ hg.mem_unitLocus_of_edge e) hp
    let inv' : ∀ x : X' _⦋0⦌, pointRing π p x.1 := fun x ↦
      (↑((vertex_mem_fullSubcomplex_iff _).1 x.2 : IsUnit (g x.1)).unit⁻¹ : pointRing π p x.1)
    obtain ⟨w₁, hw₁⟩ := IH p' hp'
      (hd.fullSubcomplex hπ hg) (fun i x ↦ f i.castSucc x.1)
      (fun i x ↦ (inv' x * c i.castSucc x.1 : pointRing π p x.1))
      (fun i _ _ e ↦ hf _ (e.map (fullSubcomplex X (unitLocus π p g)).ι))
      (fun i {x y} e ↦ by
        let e' : SSet.Edge x.1 y.1 := e.map (fullSubcomplex X (unitLocus π p g)).ι
        change (pointMap π p e').hom (inv' x * c i.castSucc x.1) = inv' y * c i.castSucc y.1
        refine (map_mul (pointMap π p e').hom (inv' x) (c i.castSucc x.1)).trans ?_
        refine congrArg₂ (· * ·) ?_ (hc _ e')
        refine (Units.eq_inv_of_mul_eq_one_left ?_)
        rw [mul_comm]
        change ((pointMap π p e').hom (inv' x) : pointRing π p y.1) * g y.1 = 1
        rw [← hg e']
        exact (map_mul (pointMap π p e').hom _ _).symm.trans
          ((congrArg _ (IsUnit.val_inv_mul _)).trans (map_one (pointMap π p e').hom)))
      (fun x ↦ by
        change ∑ i : Fin (n + 1), inv' x * c i.castSucc x.1 * f i.castSucc x.1 =
          (1 : pointRing π p x.1)
        simp only [mul_assoc, ← Finset.mul_sum]
        exact IsUnit.val_inv_mul _)
      fun i ↦ by
        obtain ⟨⟨z, hz⟩, hzinit⟩ := haff i.castSucc
        rw [vertex_mem_fullSubcomplex_iff] at hz
        obtain ⟨y', -, hy', -, hy'init⟩ := exists_isStronglyInitial_inter_unitLocus hπ hp hg
          (fun e ↦ IsNaturalElement.mem_unitLocus_of_edge (hf _) e) (hx := hz) hzinit
        obtain ⟨w, -, hw⟩ := isStronglyInitial_fullSubcomplex_of_subset
          (P := unitLocus π p g) Set.inter_subset_right
          (R := unitLocus π p' fun x ↦ f i.castSucc x.1)
          (fun x ↦ ⟨fun h ↦ ⟨h, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩, And.left⟩) hy'init
        exact ⟨w, hw⟩
    exact exists_isStronglyInitial_of_two_loci hπ hrep hglue hp hd hg hw₁ hw₂

end DerivedGeometry

end
