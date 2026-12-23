import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Principal opens of points

A point pushed forward along a localisation at a function of its ring is initial among the points
under it at which the function is invertible, and every function there is a fraction.  In an
affine part of a prestack, cut out by an initial point `o`, the points at which a function on `o`
is invertible are affine again.

## Main results

* `DerivedGeometry.exists_pointLocalisation`: localisations of points.
* `DerivedGeometry.IsLocalisationAt.exists_mul_pow_eq`: fractions.
* `DerivedGeometry.exists_isStronglyInitial_principal`: principal parts of affine parts.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B}

/-- In a localisation every element is a fraction. -/
theorem IsLocalisationAt.exists_mul_pow_eq {s t : B _⦋0⦌} {e : SSet.Edge s t}
    {a : pointRing π (𝟙 B) s} (he : IsLocalisationAt π e a) (b : pointRing π (𝟙 B) t) :
    ∃ (c : pointRing π (𝟙 B) s) (n : ℕ),
      b * (edgeMap π e).hom a ^ n = (edgeMap π e).hom c := by
  let R := pointRing π (𝟙 B) s
  let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away a)
  let ι : R ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away a))
  obtain ⟨h, hh, -⟩ := he.existsUnique S ι (IsLocalization.Away.algebraMap_isUnit a)
  let l : Localization.Away a →+* pointRing π (𝟙 B) t :=
    IsLocalization.Away.lift a (g := (edgeMap π e).hom.toRingHom) he.isUnit
  have hl : ∀ x, l (algebraMap R _ x) = (edgeMap π e).hom x := fun x =>
    IsLocalization.Away.lift_eq a he.isUnit x
  have hk : ∀ c : k, l (algebraMap k (Localization.Away a) c) = algebraMap k _ c := fun c =>
    (congrArg l (IsScalarTower.algebraMap_apply k R (Localization.Away a) c)).trans
      ((hl _).trans ((edgeMap π e).hom.commutes c))
  let l' : S ⟶ pointRing π (𝟙 B) t := CommAlgCat.ofHom { l with commutes' := hk }
  have hid : h ≫ l' = 𝟙 _ := by
    obtain ⟨g, -, hg⟩ := he.existsUnique _ (edgeMap π e) he.isUnit
    refine (hg _ ?_).trans (hg _ (Category.comp_id _)).symm
    change edgeMap π e ≫ h ≫ l' = edgeMap π e
    rw [← Category.assoc, hh]
    exact CommAlgCat.hom_ext (AlgHom.ext hl)
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj a (h.hom b : Localization.Away a)
  refine ⟨c, n, ?_⟩
  have hb : l (h.hom b) = b := congrArg (fun m => m.hom b) hid
  have := congrArg l hc
  rwa [map_mul, map_pow, hb, hl, hl] at this

/-- At a localisation of a point every element is a fraction. -/
theorem exists_mul_pointMap_pow_eq {x y : Y _⦋0⦌} {e : SSet.Edge x y} {a : pointRing π q x}
    (he : IsLocalisationAt π (e.map q) a) (b : pointRing π q y) :
    ∃ (c : pointRing π q x) (n : ℕ),
      b * (pointMap π q e).hom a ^ n = (pointMap π q e).hom c :=
  he.exists_mul_pow_eq b

variable (π q) in
/-- The identity edge induces the identity on rings. -/
theorem pointMap_edge_id (x : Y _⦋0⦌) : pointMap π q (SSet.Edge.id x) = 𝟙 _ := by
  rw [pointMap, SSet.Edge.map_id]
  exact nerve.homEquiv_id _

variable (π q) in
/-- Composable edges compose on rings. -/
theorem pointMap_compStruct {x y z : Y _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge y z}
    {e'' : SSet.Edge x z} (σ : SSet.Edge.CompStruct e e' e'') :
    pointMap π q e ≫ pointMap π q e' = pointMap π q e'' :=
  nerve.homEquiv_comp (σ.map (q ≫ π))

variable (π q) in
/-- The map of rings from an initial point is natural. -/
theorem pointMap_comp_of_isStronglyInitial {o x y : Y _⦋0⦌} (ho : IsStronglyInitial o)
    (a : SSet.Edge o x) (e : SSet.Edge x y) (b : SSet.Edge o y) :
    pointMap π q a ≫ pointMap π q e = pointMap π q b := by
  obtain ⟨σ⟩ := ho.nonempty_compStruct a e b
  exact pointMap_compStruct π q σ

variable (π q) in
/-- The ring map of an edge over a composite is that of its image. -/
theorem pointMap_map {X : SSet.{u + 1}} (f : X ⟶ Y) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    pointMap π (f ≫ q) e = pointMap π q (e.map f) :=
  rfl

/-- An edge between points of a full simplicial subset is an edge of it. -/
theorem exists_edge_fullSubcomplex {X : SSet.{u}} {U : Set (X _⦋0⦌)}
    {x y : (fullSubcomplex X U : SSet.{u}) _⦋0⦌} (e : SSet.Edge x.1 y.1) :
    ∃ e' : SSet.Edge x y, e'.map (fullSubcomplex X U).ι = e := by
  have h₁ : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm e.edge) ∈ U := by
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]
    exact (vertex_mem_fullSubcomplex_iff _).1 x.2
  have h₀ : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫
      SSet.yonedaEquiv.symm e.edge) ∈ U := by
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq]
    exact (vertex_mem_fullSubcomplex_iff _).1 y.2
  obtain ⟨t, ht⟩ := exists_lift_arm _ h₁ h₀
  have he : e.edge = (SSet.yonedaEquiv t).1 := by
    have h := congrArg SSet.yonedaEquiv ht
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h.symm
  exact ⟨SSet.Edge.mk (SSet.yonedaEquiv t) (Subtype.ext ((congrArg _ he.symm).trans e.src_eq))
    (Subtype.ext ((congrArg _ he.symm).trans e.tgt_eq)), SSet.Edge.ext he.symm⟩

variable [SSet.Quasicategory B] (hπ : HasLocalisations π) (hq : SSet.leftFibrations q)

include hπ hq

/-- **Localisations of points.** Every point pushes forward to one at which a given function is
invertible, through which the other such pushforwards factor. -/
theorem exists_pointLocalisation (y : Y _⦋0⦌) (a : pointRing π q y) :
    ∃ (y₁ : Y _⦋0⦌) (e : SSet.Edge y y₁), IsLocalisationAt π (e.map q) a ∧
      ∀ (y' : Y _⦋0⦌) (f : SSet.Edge y y'), IsUnit ((pointMap π q f).hom a) →
        ∃ g : SSet.Edge y₁ y', pointMap π q e ≫ pointMap π q g = pointMap π q f := by
  have : SSet.Quasicategory Y := quasicategory_of_leftFibrations hq
  obtain ⟨L, σ, hσ, l, hl, rfl⟩ : ∃ (L : SSet.{u + 1}) (σ : L ⟶ Y), SSet.leftFibrations σ ∧
      ∃ l : L _⦋0⦌, IsStronglyInitial l ∧ σ.app _ l = y :=
    ⟨_, _, altSlice.leftFibrations_forget _, exists_slice_vertex y⟩
  let r : ∀ x : L _⦋0⦌, pointRing π (σ ≫ q) x := fun x =>
    (pointMap π (σ ≫ q) (hl.nonempty_edge x).some).hom a
  have hr : IsNaturalElement π (σ ≫ q) r := fun {x x'} e => congrArg (fun m => m.hom a)
    (pointMap_comp_of_isStronglyInitial π (σ ≫ q) hl _ e _)
  have hself : ∀ e : SSet.Edge l l, pointMap π (σ ≫ q) e = 𝟙 _ := fun e => by
    have h := pointMap_comp_of_isStronglyInitial π (σ ≫ q) hl (SSet.Edge.id l) e (SSet.Edge.id l)
    rwa [pointMap_edge_id, Category.id_comp] at h
  have hrl : r l = a := congrArg (fun m => m.hom a) (hself _)
  obtain ⟨l₁, e, hl₁, he, hinit⟩ := exists_isStronglyInitial_inter_unitLocus hπ
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hσ hq) hr (P := Set.univ)
    (fun _ => id) (hx := Set.mem_univ _) (isStronglyInitial_univ hl)
  rw [hrl] at he
  refine ⟨σ.app _ l₁, e.map σ, ?_, fun y' f hf => ?_⟩
  · exact he
  obtain ⟨f₁, hf₁, hf₁σ⟩ := hσ.exists_lift_edge l f.edge f.src_eq
  obtain rfl : σ.app _ (L.δ 0 f₁) = y' := by
    rw [SSet.δ_naturality_apply σ 0 f₁, hf₁σ, f.tgt_eq]
  let f' : SSet.Edge l (L.δ 0 f₁) := SSet.Edge.mk f₁ hf₁ rfl
  obtain rfl : f'.map σ = f := SSet.Edge.ext hf₁σ
  have hmem : L.δ 0 f₁ ∈ Set.univ ∩ unitLocus π (σ ≫ q) r := by
    refine ⟨Set.mem_univ _, ?_⟩
    change IsUnit (r (L.δ 0 f₁))
    rw [← hr f', hrl]
    exact hf
  obtain ⟨g⟩ := hinit.nonempty_edge ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hmem⟩
  let g' : SSet.Edge l₁ (L.δ 0 f₁) := g.map (fullSubcomplex L _).ι
  exact ⟨g'.map σ, pointMap_comp_of_isStronglyInitial π (σ ≫ q) hl e g' f'⟩

/-- **Principal parts of affine parts.** Where a function on the initial point of an affine part
is invertible there is an affine part again. -/
theorem exists_isStronglyInitial_principal {U : Set (Y _⦋0⦌)}
    (hU : ∀ x y, SSet.Edge x y → x ∈ U → y ∈ U)
    {o : (fullSubcomplex Y U : SSet.{u + 1}) _⦋0⦌} (ho : IsStronglyInitial o)
    (h : pointRing π q o.1) :
    let P : Set (Y _⦋0⦌) :=
      {x | x ∈ U ∧ ∃ e : SSet.Edge o.1 x, IsUnit ((pointMap π q e).hom h)}
    (∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) ∧
      ∃ v : (fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v := by
  intro P
  have : SSet.Quasicategory Y := quasicategory_of_leftFibrations hq
  let ι := (fullSubcomplex Y U).ι
  let r : ∀ x : (fullSubcomplex Y U : SSet.{u + 1}) _⦋0⦌, pointRing π (ι ≫ q) x := fun x =>
    (pointMap π (ι ≫ q) (ho.nonempty_edge x).some).hom h
  have hr : IsNaturalElement π (ι ≫ q) r := fun {x x'} e => congrArg (fun m => m.hom h)
    (pointMap_comp_of_isStronglyInitial π (ι ≫ q) ho _ e _)
  have hmem : ∀ (x : Y _⦋0⦌) (hx : x ∈ U), x ∈ P ↔
      (⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩ :
        (fullSubcomplex Y U : SSet.{u + 1}) _⦋0⦌) ∈ unitLocus π (ι ≫ q) r := by
    intro x hx
    let x' : (fullSubcomplex Y U : SSet.{u + 1}) _⦋0⦌ :=
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
    refine ⟨fun ⟨_, e, he⟩ => ?_, fun hu => ⟨hx, (ho.nonempty_edge x').some.map ι, hu⟩⟩
    obtain ⟨e', he''⟩ := exists_edge_fullSubcomplex (x := o) (y := x') e
    have he' : pointMap π (ι ≫ q) e' = pointMap π q e :=
      (pointMap_map π q ι e').trans (congrArg (fun d => pointMap π q d) he'')
    change IsUnit ((pointMap π (ι ≫ q) (ho.nonempty_edge x').some).hom h)
    rw [← pointMap_comp_of_isStronglyInitial π (ι ≫ q) ho (SSet.Edge.id o) e'
      (ho.nonempty_edge x').some, pointMap_edge_id, Category.id_comp, he']
    exact he
  refine ⟨fun x y e hx => ?_, ?_⟩
  · refine (hmem y (hU x y e hx.1)).2 (hr.mem_unitLocus_of_edge ?_ ((hmem x hx.1).1 hx))
    exact (exists_edge_fullSubcomplex (x := (⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx.1⟩ :
        (fullSubcomplex Y U : SSet.{u + 1}) _⦋0⦌))
      (y := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 (hU x y e hx.1)⟩) e).choose
  obtain ⟨x₁, -, hx₁, -, hinit⟩ := exists_isStronglyInitial_inter_unitLocus hπ
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ fun e h => hU _ _ e h) hq) hr (P := Set.univ)
    (fun _ => id) (hx := Set.mem_univ _) (isStronglyInitial_univ ho)
  have hxU : x₁.1 ∈ U := (vertex_mem_fullSubcomplex_iff _).1 x₁.2
  refine ⟨⟨x₁.1, (vertex_mem_fullSubcomplex_iff _).2 ((hmem x₁.1 hxU).2 hx₁.2)⟩, fun n τ hτ => ?_⟩
  have hPU : ∀ b, ((τ ≫ (fullSubcomplex Y P).ι).app (op ⦋0⦌) b) ∈ U := fun b =>
    ((vertex_mem_fullSubcomplex_iff (P := P) _).1 (τ.app _ b).2).1
  let τ₁ := SSet.Subcomplex.lift (τ ≫ (fullSubcomplex Y P).ι) (range_le_fullSubcomplex _ hPU)
  have hloc : ∀ b, τ₁.app (op ⦋0⦌) b ∈ Set.univ ∩ unitLocus π (ι ≫ q) r := fun b =>
    ⟨Set.mem_univ _, (hmem _ (hPU b)).1
      ((vertex_mem_fullSubcomplex_iff (P := P) _).1 (τ.app _ b).2)⟩
  obtain ⟨η, hη⟩ := hinit n (SSet.Subcomplex.lift τ₁ (range_le_fullSubcomplex _ hloc)) (by
    apply Subtype.ext
    apply Subtype.ext
    change (τ.app _ (boundaryVertex n 0)).1 = _
    rw [hτ])
  refine ⟨SSet.Subcomplex.lift (η ≫ (fullSubcomplex _ _).ι ≫ ι) (range_le_fullSubcomplex _ fun b =>
    (hmem _ ((vertex_mem_fullSubcomplex_iff _).1 (η.app _ b).1.2)).2
      ((vertex_mem_fullSubcomplex_iff _).1 (η.app _ b).2).2), ?_⟩
  rw [← cancel_mono (fullSubcomplex Y P).ι, Category.assoc, SSet.Subcomplex.lift_ι,
    reassoc_of% hη]
  simp only [τ₁, ι, SSet.Subcomplex.lift_ι_assoc, SSet.Subcomplex.lift_ι]

end DerivedGeometry

end
