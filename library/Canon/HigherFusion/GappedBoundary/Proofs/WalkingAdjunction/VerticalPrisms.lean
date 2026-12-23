import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CompletePower
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Prisms with invertible vertical edges in a complete Segal space

For a simplicial set `K` a prism on `K` in a simplicial space `X` is a map out of `Δ¹ ⊗ K`; it is
vertically invertible when its edge over every vertex of `K` is invertible. In a complete Segal
space the vertically invertible prisms on a simplex are, up to homotopy, the degenerate ones: this
holds for a point and for an edge, passes along unions and along inner anodyne maps, and hence
holds for every simplex.

## Main results

* `HigherFusion.Prism.isWeakEquivalence_degenerate`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift discreteSpace discreteSpaceMap)
open Canon.SimplicialSpace (evalStd evalStd_naturality)

universe u

namespace HigherFusion.Prism

variable {X : Canon.SimplicialSpace.{u}} {K L : SSet.{u}}

/-- The edge of the product with the interval over a vertex. -/
noncomputable def edgeAt (x : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ K :=
  lift (𝟙 _) (SSet.const x)

/-- The edge of a prism over a vertex. -/
noncomputable def edge (X : Canon.SimplicialSpace.{u}) (x : K _⦋0⦌) :
    mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ K)) X ⟶ X _⦋1⦌ :=
  mapSpace.precomp (discreteSpaceMap (edgeAt x)) X ≫ (evalStd ⦋1⦌ X).hom

theorem edgeAt_comp (c : K ⟶ L) (x : K _⦋0⦌) :
    edgeAt x ≫ (Δ[1] : SSet.{u}) ◁ c = edgeAt (c.app _ x) := by
  simp [edgeAt]

theorem precomp_discreteSpaceMap_id (K : SSet.{u}) :
    mapSpace.precomp (discreteSpaceMap (𝟙 K)) X = 𝟙 _ :=
  (congrArg (mapSpace.precomp · X) (Functor.whiskerRight_id' _)).trans (mapSpace.precomp_id _ _)

theorem precomp_edge (c : K ⟶ L) (x : K _⦋0⦌) :
    mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ c)) X ≫ edge X x =
      edge X (c.app _ x) := by
  rw [edge, edge, ← reassoc_of% mapSpace.precomp_comp, ← Functor.whiskerRight_comp, edgeAt_comp]

/-- The components of the invertible edges. -/
abbrev invertibleClasses (X : Canon.SimplicialSpace.{u}) : Set (SSet.π₀ (X _⦋1⦌)) :=
  {c | ∃ f, SSet.π₀.mk f = c ∧ X.IsInvertibleEdge f}

/-- The components of the vertically invertible prisms. -/
def verticalClasses (X : Canon.SimplicialSpace.{u}) (K : SSet.{u}) :
    Set (SSet.π₀ (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ K)) X)) :=
  {c | ∀ x : K _⦋0⦌, SSet.mapπ₀ (edge X x) c ∈ invertibleClasses X}

/-- The space of vertically invertible prisms. -/
abbrev vertical (X : Canon.SimplicialSpace.{u}) (K : SSet.{u}) : SSet.{u} :=
  (componentsSubcomplex (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ K)) X)
    (verticalClasses X K) : SSet)

/-- The vertically invertible prisms among all. -/
abbrev verticalι (X : Canon.SimplicialSpace.{u}) (K : SSet.{u}) :
    vertical X K ⟶ mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ K)) X :=
  (componentsSubcomplex _ _).ι

theorem lift_verticalι {A : SSet.{u}}
    (f : A ⟶ mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ K)) X) (hf) :
    componentsLift (verticalClasses X K) f hf ≫ verticalι X K = f :=
  Canon.componentsLift_ι _ _ _

theorem verticalι_edge_mem (x : K _⦋0⦌) (y : (vertical X K) _⦋0⦌) :
    SSet.π₀.mk ((verticalι X K ≫ edge X x).app _ y) ∈ invertibleClasses X := by
  have h := Canon.π₀_mk_mem_of_componentsSubcomplex _ y x
  rw [SSet.mapπ₀_mk] at h
  exact h

/-- Degenerate prisms are vertically invertible. -/
theorem snd_edge (x : K _⦋0⦌) :
    mapSpace.precomp (discreteSpaceMap (snd (Δ[1] : SSet.{u}) K)) X ≫ edge X x =
      mapSpace.precomp (discreteSpaceMap (SSet.yonedaEquiv.symm x)) X ≫
        (evalStd ⦋0⦌ X).hom ≫ X.σ 0 := by
  rw [edge, ← reassoc_of% mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
    show X.σ 0 = X.map (SimplexCategory.σ (0 : Fin 1)).op from rfl, ← evalStd_naturality,
    ← reassoc_of% mapSpace.precomp_comp, ← Functor.whiskerRight_comp]
  refine congrArg (fun t ↦ mapSpace.precomp (discreteSpaceMap t) X ≫ _) ?_
  rw [edgeAt, CartesianMonoidalCategory.lift_snd]
  refine SSet.hom_ext fun l ↦ ?_
  ext a
  refine congrArg (fun f : l.unop ⟶ ⦋0⦌ ↦ K.map f.op x) ?_
  exact Subsingleton.elim _ _

/-- The degenerate prism on a map out of `K`. -/
noncomputable def degenerate (X : Canon.SimplicialSpace.{u}) (K : SSet.{u}) :
    mapSpace (discreteSpace K) X ⟶ vertical X K :=
  componentsLift _ (mapSpace.precomp (discreteSpaceMap (snd (Δ[1] : SSet.{u}) K)) X)
    fun y x ↦ by
      rw [SSet.mapπ₀_mk]
      exact ⟨_, rfl, by
        rw [← NatTrans.comp_app_apply, snd_edge, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
        exact X.isInvertibleEdge_σ _⟩

theorem degenerate_ι : degenerate X K ≫ verticalι X K =
    mapSpace.precomp (discreteSpaceMap (snd (Δ[1] : SSet.{u}) K)) X :=
  Canon.componentsLift_ι _ _ _

/-- Restriction of vertically invertible prisms. -/
noncomputable def restrict (X : Canon.SimplicialSpace.{u}) (c : K ⟶ L) :
    vertical X L ⟶ vertical X K :=
  componentsLift _
    (verticalι X L ≫ mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ c)) X) fun y x ↦ by
      rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, Category.assoc, precomp_edge]
      exact verticalι_edge_mem _ y

theorem restrict_ι (c : K ⟶ L) : restrict X c ≫ verticalι X K =
    verticalι X L ≫ mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ c)) X :=
  Canon.componentsLift_ι _ _ _

theorem lift_restrict_ι {A : SSet.{u}} (c : K ⟶ L)
    (f : A ⟶ mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ L)) X) (hf) :
    componentsLift (verticalClasses X L) f hf ≫ restrict X c ≫ verticalι X K =
      f ≫ mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ c)) X := by
  rw [restrict_ι, ← Category.assoc]
  exact congrArg (· ≫ _) (lift_verticalι f hf)

theorem degenerate_restrict (c : K ⟶ L) :
    degenerate X L ≫ restrict X c =
      mapSpace.precomp (discreteSpaceMap c) X ≫ degenerate X K := by
  rw [← cancel_mono (verticalι X K), Category.assoc, Category.assoc, restrict_ι, degenerate_ι,
    reassoc_of% degenerate_ι, ← mapSpace.precomp_comp, ← mapSpace.precomp_comp,
    ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp,
    CartesianMonoidalCategory.whiskerLeft_snd]

variable (hF : X.IsDiscretelyFibrant)

include hF

theorem fibration_restrict (c : K ⟶ L) [Mono c] : Fibration (restrict X c) := by
  have : Mono ((Δ[1] : SSet.{u}) ◁ c) := ⟨fun f g w ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ fst _ _) ((cancel_mono c).1 (by simpa using w =≫ snd _ _))⟩
  have := hF ((Δ[1] : SSet.{u}) ◁ c) inferInstance
  have := Canon.fibration_componentsSubcomplex_ι _ (verticalClasses X L)
  have : Fibration (restrict X c ≫ verticalι X K) := by
    rw [restrict_ι]
    infer_instance
  rw [SSet.modelCategoryQuillen.fibration_iff] at this ⊢
  intro A B i hi
  have := this i hi
  refine ⟨fun {s t} w ↦ ?_⟩
  have sq : CommSq s i (restrict X c ≫ verticalι X K) (t ≫ verticalι X K) :=
    ⟨by rw [reassoc_of% w.w]⟩
  exact CommSq.HasLift.mk' ⟨sq.lift, sq.fac_left,
    (cancel_mono (verticalι X K)).1 (by rw [Category.assoc, sq.fac_right])⟩

theorem kanComplex_vertical (K : SSet.{u}) : SSet.KanComplex (vertical X K) := by
  have := hF.kanComplex_mapSpace ((Δ[1] : SSet.{u}) ⊗ K)
  have := Canon.fibration_componentsSubcomplex_ι _ (verticalClasses X K)
  exact isFibrant_of_fibration (verticalι X K)

omit hF in
/-- Restriction along a map that is onto on vertices is the base change of restriction of all
prisms. -/
theorem isPullback_restrict_ι (c : K ⟶ L) (hc : Function.Surjective (c.app (op ⦋0⦌))) :
    IsPullback (restrict X c) (verticalι X L) (verticalι X K)
      (mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ c)) X) := by
  refine ⟨⟨restrict_ι c⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ componentsLift _ s.snd fun y x ↦ ?_)
    (fun s ↦ ?_) (fun s ↦ Canon.componentsLift_ι _ _ _) fun s m _ hm ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hc x
    rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← precomp_edge, ← Category.assoc, ← s.condition,
      Category.assoc, NatTrans.comp_app_apply]
    exact verticalι_edge_mem x _
  · exact (cancel_mono (verticalι X K)).1
      ((Category.assoc _ _ _).trans ((lift_restrict_ι c _ _).trans s.condition.symm))
  · rw [← cancel_mono (verticalι X L), hm]
    exact (Canon.componentsLift_ι _ _ _).symm

omit hF in
/-- A union of shapes has as vertically invertible prisms the compatible pairs of them. -/
theorem isPullback_restrict {P Q R S : SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S}
    {d : R ⟶ S} (sq : IsPushout a b c d) :
    IsPullback (restrict X c) (restrict X d) (restrict X a) (restrict X b) := by
  have pb := mapSpace.isPullback_precomp
    (Canon.isPushout_discreteSpaceMap (sq.map (tensorLeft (Δ[1] : SSet.{u})))) X
  have hv := sq.map ((evaluation _ _).obj (op (⦋0⦌ : SimplexCategory)))
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
    componentsLift _ (pb.lift (s.fst ≫ verticalι X Q)
    (s.snd ≫ verticalι X R) ?_) fun y x ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₁ h₂ ↦ ?_⟩⟩
  · rw [← cancel_mono (verticalι X P), Category.assoc, Category.assoc, restrict_ι, restrict_ι,
      reassoc_of% (restrict_ι (X := X) c), reassoc_of% (restrict_ι (X := X) d)]
    exact congrArg (verticalι X S ≫ ·) pb.w
  · have := s.condition =≫ verticalι X P
    simp only [Category.assoc, restrict_ι] at this
    simp only [Category.assoc]
    exact this
  · rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]
    obtain ⟨z, hz⟩ | ⟨z, hz⟩ := Types.eq_or_eq_of_isPushout hv x
    · subst hz
      erw [← precomp_edge c z]
      erw [pb.lift_fst_assoc]
      rw [Category.assoc, NatTrans.comp_app_apply]
      exact verticalι_edge_mem z _
    · subst hz
      erw [← precomp_edge d z]
      erw [pb.lift_snd_assoc]
      rw [Category.assoc, NatTrans.comp_app_apply]
      exact verticalι_edge_mem z _
  · exact (cancel_mono (verticalι X Q)).1
      ((Category.assoc _ _ _).trans ((lift_restrict_ι c _ _).trans (pb.lift_fst _ _ _)))
  · exact (cancel_mono (verticalι X R)).1
      ((Category.assoc _ _ _).trans ((lift_restrict_ι d _ _).trans (pb.lift_snd _ _ _)))
  · refine (cancel_mono (verticalι X S)).1 (Eq.trans ?_ (lift_verticalι _ _).symm)
    refine pb.hom_ext ?_ ?_
    · rw [pb.lift_fst, ← h₁, Category.assoc, Category.assoc, restrict_ι]
      rfl
    · rw [pb.lift_snd, ← h₂, Category.assoc, Category.assoc, restrict_ι]
      rfl

omit hF in
theorem of_iso (e : K ≅ L) (h : Canon.IsWeakEquivalence (degenerate X K)) :
    Canon.IsWeakEquivalence (degenerate X L) := by
  have comp : ∀ {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C),
      restrict X (f ≫ g) = restrict X g ≫ restrict X f := fun f g ↦ by
    rw [← cancel_mono (verticalι X _), Category.assoc, restrict_ι, restrict_ι,
      reassoc_of% restrict_ι, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
      ← MonoidalCategory.whiskerLeft_comp]
  have one : ∀ A : SSet.{u}, restrict X (𝟙 A) = 𝟙 _ := fun A ↦ by
    rw [← cancel_mono (verticalι X _), restrict_ι, MonoidalCategory.whiskerLeft_id,
      precomp_discreteSpaceMap_id, Category.comp_id, Category.id_comp]
  let i : vertical X L ≅ vertical X K :=
    { hom := restrict X e.hom
      inv := restrict X e.inv
      hom_inv_id := by rw [← comp, e.inv_hom_id, one]
      inv_hom_id := by rw [← comp, e.hom_inv_id, one] }
  have : IsIso i.hom := i.isIso_hom
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso i.hom)).1 ?_
  change Canon.IsWeakEquivalence (degenerate X L ≫ restrict X e.hom)
  rw [degenerate_restrict]
  exact (Canon.IsWeakEquivalence.of_isIso
    (Canon.mapSpace.isoOfIso (Functor.isoWhiskerRight e.symm _) X).hom).comp h

/-- The property passes to unions. -/
theorem of_isPushout {P Q R S : SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S} {d : R ⟶ S}
    [Mono a] (sq : IsPushout a b c d) (hP : Canon.IsWeakEquivalence (degenerate X P))
    (hQ : Canon.IsWeakEquivalence (degenerate X Q))
    (hR : Canon.IsWeakEquivalence (degenerate X R)) :
    Canon.IsWeakEquivalence (degenerate X S) := by
  have pb := mapSpace.isPullback_precomp (Canon.isPushout_discreteSpaceMap sq) X
  have pb' := isPullback_restrict (X := X) sq
  have := hF a inferInstance
  have := fibration_restrict hF a
  have := hF.kanComplex_mapSpace P
  have := hF.kanComplex_mapSpace R
  have := kanComplex_vertical hF P
  have := kanComplex_vertical hF R
  have hm := Canon.IsWeakEquivalence.pullback_map (degenerate_restrict (X := X) a).symm
    (degenerate_restrict (X := X) b).symm hQ hR hP
  have e : degenerate X S = pb.isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _
      (degenerate_restrict (X := X) a).symm (degenerate_restrict (X := X) b).symm ≫
        pb'.isoPullback.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply pullback.hom_ext <;>
      simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
        degenerate_restrict]
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (hm.comp (Canon.IsWeakEquivalence.of_isIso _))

variable (hX : X.IsCompleteSegalSpace)

include hX

/-- The property passes along inner anodyne maps that are onto on vertices. -/
theorem of_innerAnodyne {c : K ⟶ L} (hc : SSet.innerAnodyneExtensions c)
    (hv : Function.Surjective (c.app (op ⦋0⦌)))
    (hK : Canon.IsWeakEquivalence (degenerate X K)) :
    Canon.IsWeakEquivalence (degenerate X L) := by
  have h₁ : X.restrictionEquivalences c :=
    Canon.SimplicialSpace.restrictionEquivalences_of_innerAnodyne hF hX.toIsSegalSpace hc
  have h₂ : X.restrictionEquivalences ((Δ[1] : SSet.{u}) ◁ c) :=
    Canon.SimplicialSpace.restrictionEquivalences_of_innerAnodyne hF hX.toIsSegalSpace
      (SSet.innerAnodyneExtensions.whiskerLeft hc _)
  have h₃ : Canon.IsWeakEquivalence (restrict X c) :=
    .of_rlp (MorphismProperty.of_isPullback (isPullback_restrict_ι c hv).flip h₂)
  refine (Canon.IsWeakEquivalence.comp_iff_left h₃).1 ?_
  rw [degenerate_restrict]
  exact (Canon.IsWeakEquivalence.of_rlp h₁).comp hK

omit hF in
/-- The prisms on a point are the edges. -/
theorem of_point : Canon.IsWeakEquivalence (degenerate X (Δ[0] : SSet.{u})) := by
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have : IsIso (edgeAt p) :=
    ⟨fst _ _, by simp [edgeAt], CartesianMonoidalCategory.hom_ext _ _ (by simp [edgeAt])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let e : mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ Δ[0])) X ≅ X _⦋1⦌ :=
    mapSpace.isoOfIso (Functor.isoWhiskerRight (asIso (edgeAt p)).symm _) X ≪≫ evalStd ⦋1⦌ X
  have he : e.hom = edge X p := rfl
  let f : vertical X (Δ[0] : SSet.{u}) ⟶ (X.invertibleEdges : SSet) :=
    componentsLift _ (verticalι X _ ≫ edge X p) fun y ↦ verticalι_edge_mem p y
  let g : (X.invertibleEdges : SSet) ⟶ vertical X (Δ[0] : SSet.{u}) :=
    componentsLift _ (X.invertibleEdges.ι ≫ e.inv) fun y x ↦ by
      obtain rfl : x = p := SSet.stdSimplex.obj₀Equiv.injective (Fin.eq_zero _ |>.trans
        (Fin.eq_zero _).symm)
      rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, Category.assoc, ← he, e.inv_hom_id,
        Category.comp_id]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex _ y
  have hf : f ≫ X.invertibleEdges.ι = verticalι X _ ≫ edge X p := Canon.componentsLift_ι _ _ _
  have hg : g ≫ verticalι X _ = X.invertibleEdges.ι ≫ e.inv := Canon.componentsLift_ι _ _ _
  have : IsIso f := ⟨g, by
    rw [← cancel_mono (verticalι X _), Category.assoc, hg, reassoc_of% hf, ← he, e.hom_inv_id,
      Category.comp_id, Category.id_comp], by
    rw [← cancel_mono X.invertibleEdges.ι, Category.assoc, hf, reassoc_of% hg, ← he,
      e.inv_hom_id, Category.comp_id, Category.id_comp]⟩
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso f)).1 ?_
  have : degenerate X _ ≫ f = (evalStd ⦋0⦌ X).hom ≫ X.toInvertibleEdges := by
    rw [← cancel_mono X.invertibleEdges.ι, Category.assoc, Category.assoc,
      hf, reassoc_of% degenerate_ι, snd_edge,
      show X.toInvertibleEdges ≫ X.invertibleEdges.ι = X.σ 0 from SSet.Subcomplex.lift_ι _ _]
    have : SSet.yonedaEquiv.symm p = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [this, precomp_discreteSpaceMap_id, Category.id_comp]
  rw [this]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp hX.complete

/-- The prisms on an edge: a square with invertible vertical sides is its long edge. -/
theorem of_interval : Canon.IsWeakEquivalence (degenerate X (Δ[1] : SSet.{u})) := by
  have := fun a ↦ hX.isKan a
  let φA := lift (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2)))
    (SSet.stdSimplex.{u}.map (SimplexCategory.σ (1 : Fin 2)))
  let φB := lift (SSet.stdSimplex.{u}.map (SimplexCategory.σ (1 : Fin 2)))
    (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2)))
  let A := mapSpace.precomp (discreteSpaceMap φA) X ≫ (evalStd ⦋2⦌ X).hom
  let B := mapSpace.precomp (discreteSpaceMap φB) X ≫ (evalStd ⦋2⦌ X).hom
  have pbQ : IsPullback A B (X.face₂ 1) (X.face₂ 1) :=
    (mapSpace.isPullback_precomp (Canon.isPushout_discreteSpaceMap
        Canon.SimplicialSpace.isPushout_squareTriangles) X).of_iso
      (Iso.refl _) (evalStd ⦋2⦌ X) (evalStd ⦋2⦌ X) (evalStd ⦋1⦌ X) (by simp [A, φA])
      (by simp [B, φB])
      (evalStd_naturality (SimplexCategory.δ (1 : Fin 3)) X)
      (evalStd_naturality (SimplexCategory.δ (1 : Fin 3)) X)
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i ↦ SSet.stdSimplex.obj₀Equiv.symm i
  have hvA : A ≫ X.face₂ 0 = edge X (v 1) := by
    change A ≫ X.map (SimplexCategory.δ (0 : Fin 3)).op = _
    rw [Category.assoc, ← evalStd_naturality, ← reassoc_of% mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, edge]
    refine congrArg (fun t ↦ mapSpace.precomp (discreteSpaceMap t) X ≫ _) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_) <;>
    ext k <;> fin_cases k <;> rfl
  have hvB : B ≫ X.face₂ 2 = edge X (v 0) := by
    change B ≫ X.map (SimplexCategory.δ (2 : Fin 3)).op = _
    rw [Category.assoc, ← evalStd_naturality, ← reassoc_of% mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, edge]
    refine congrArg (fun t ↦ mapSpace.precomp (discreteSpaceMap t) X ≫ _) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_) <;>
    ext k <;> fin_cases k <;> rfl
  have hdA : degenerate X _ ≫ verticalι X _ ≫ A = (evalStd ⦋1⦌ X).hom ≫ X.deg₁ 1 := by
    rw [reassoc_of% degenerate_ι, ← reassoc_of% mapSpace.precomp_comp,
      show X.deg₁ 1 = X.map (SimplexCategory.σ (1 : Fin 2)).op from rfl, ← evalStd_naturality,
      ← Functor.whiskerRight_comp, CartesianMonoidalCategory.lift_snd]
  have hdB : degenerate X _ ≫ verticalι X _ ≫ B = (evalStd ⦋1⦌ X).hom ≫ X.deg₁ 0 := by
    rw [reassoc_of% degenerate_ι, ← reassoc_of% mapSpace.precomp_comp,
      show X.deg₁ 0 = X.map (SimplexCategory.σ (0 : Fin 2)).op from rfl, ← evalStd_naturality,
      ← Functor.whiskerRight_comp, CartesianMonoidalCategory.lift_snd]
  let ι := X.invertibleEdges.ι
  have hι : X.toInvertibleEdges ≫ ι = X.deg₀ := SSet.Subcomplex.lift_ι _ _
  have : Fibration ι := Canon.fibration_componentsSubcomplex_ι (X _⦋1⦌) (invertibleClasses X)
  have : Fibration (X.face₂ 1) := hF.fibration_map (SimplexCategory.δ (1 : Fin 3))
  let TR := pullback (X.face₂ 0) ι
  let TL := pullback (X.face₂ 2) ι
  let dR : TR ⟶ X _⦋1⦌ := pullback.fst _ _ ≫ X.face₂ 1
  let dL : TL ⟶ X _⦋1⦌ := pullback.fst _ _ ≫ X.face₂ 1
  have : Fibration (pullback.fst (X.face₂ 0) ι) := Canon.fibration_pullback_fst _ _
  have : Fibration (pullback.fst (X.face₂ 2) ι) := Canon.fibration_pullback_fst _ _
  have : Fibration dR := inferInstanceAs (Fibration (_ ≫ _))
  have : SSet.KanComplex TL := isFibrant_of_fibration (pullback.fst (X.face₂ 2) ι)
  let sT : X _⦋1⦌ ⟶ pullback dR dL := pullback.lift
    (pullback.lift (X.deg₁ 1) (X.face₁ 0 ≫ X.toInvertibleEdges) (by
      rw [Category.assoc, hι]
      exact X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl))
    (pullback.lift (X.deg₁ 0) (X.face₁ 1 ≫ X.toInvertibleEdges) (by
      rw [Category.assoc, hι]
      exact X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)))
    (by
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]
      exact (X.δ_comp_σ_self (i := (1 : Fin 2))).trans (X.δ_comp_σ_succ (i := (0 : Fin 2))).symm)
  have hsT : Canon.IsWeakEquivalence sT := by
    obtain ⟨hL, hR⟩ := hF.isWeakEquivalence_longEdge hX
    have hfst : Canon.IsWeakEquivalence (pullback.fst dR dL) :=
      Canon.IsWeakEquivalence.of_isPullback hL (IsPullback.of_hasPullback dR dL)
    refine (Canon.IsWeakEquivalence.comp_iff_left (hfst.comp hR)).1 ?_
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc,
      show X.deg₁ 1 ≫ X.face₂ 1 = 𝟙 _ from X.δ_comp_σ_self (i := (1 : Fin 2))]
    exact Canon.IsWeakEquivalence.id _
  let side : Fin 2 → (vertical X (Δ[1] : SSet.{u}) ⟶ (X.invertibleEdges : SSet)) := fun i ↦
    componentsLift _ (verticalι X _ ≫ edge X (v i)) fun y ↦ verticalι_edge_mem _ y
  let J : pullback dR dL ⟶ mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ Δ[1])) X :=
    pbQ.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (by simpa [dL, dR] using pullback.condition (f := dR) (g := dL))
  have hJ : ∀ y x, SSet.mapπ₀ (edge X x) (SSet.π₀.mk (J.app (op ⦋0⦌) y)) ∈
      invertibleClasses X := fun y x ↦ by
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]
    fin_cases i
    · erw [← hvB, pbQ.lift_snd_assoc]
      rw [Category.assoc, pullback.condition, ← Category.assoc, NatTrans.comp_app_apply]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex _ _
    · erw [← hvA, pbQ.lift_fst_assoc]
      rw [Category.assoc, pullback.condition, ← Category.assoc, NatTrans.comp_app_apply]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex _ _
  let J' : pullback dR dL ⟶ vertical X (Δ[1] : SSet.{u}) := componentsLift _ J hJ
  let K' : vertical X (Δ[1] : SSet.{u}) ⟶ pullback dR dL := pullback.lift
    (pullback.lift (verticalι X _ ≫ A) (side 1)
      (by rw [Category.assoc, hvA]; exact (Canon.componentsLift_ι _ _ _).symm))
    (pullback.lift (verticalι X _ ≫ B) (side 0)
      (by rw [Category.assoc, hvB]; exact (Canon.componentsLift_ι _ _ _).symm))
    (by simp only [dL, dR, pullback.lift_fst_assoc, Category.assoc, pbQ.w])
  have hJι : J' ≫ verticalι X _ = J := Canon.componentsLift_ι _ _ _
  have hKJ : K' ≫ J' = 𝟙 _ := by
    rw [← cancel_mono (verticalι X _), Category.assoc, hJι, Category.id_comp]
    refine pbQ.hom_ext ?_ ?_
    · simp only [K', J, Category.assoc, pbQ.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [K', J, Category.assoc, pbQ.lift_snd, pullback.lift_snd_assoc, pullback.lift_fst]
  have hJK : J' ≫ K' = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (pullback.fst (X.face₂ 0) ι)]
      simp only [K', Category.assoc, pullback.lift_fst, Category.id_comp, reassoc_of% hJι, J,
        pbQ.lift_fst]
    · rw [← cancel_mono (pullback.fst (X.face₂ 2) ι)]
      simp only [K', Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst,
        Category.id_comp, reassoc_of% hJι, J, pbQ.lift_snd]
  have : IsIso J' := ⟨K', hJK, hKJ⟩
  have key : degenerate X (Δ[1] : SSet.{u}) = ((evalStd ⦋1⦌ X).hom ≫ sT) ≫ J' := by
    rw [← cancel_mono (verticalι X _), Category.assoc, hJι]
    refine pbQ.hom_ext ?_ ?_
    · simp only [Category.assoc, J, sT, pbQ.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        hdA]
    · simp only [Category.assoc, J, sT, pbQ.lift_snd, pullback.lift_snd_assoc, pullback.lift_fst,
        hdB]
  rw [key]
  exact ((Canon.IsWeakEquivalence.of_isIso _).comp hsT).comp
    (Canon.IsWeakEquivalence.of_isIso J')

/-- **Vertically invertible prisms on a simplex are degenerate**, up to homotopy. -/
theorem isWeakEquivalence_degenerate (m : ℕ) :
    Canon.IsWeakEquivalence (degenerate X (Δ[m] : SSet.{u})) := by
  induction m with
  | zero => exact of_point hX
  | succ m ih =>
    rw [Nat.add_comm]
    let f := SSet.stdSimplex.{u}.map (Canon.SimplicialSpace.frontIncl 1 m)
    let b := SSet.stdSimplex.{u}.map (Canon.SimplicialSpace.backIncl 1 m)
    let o := SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1 + m⦌
      ⟨1, Nat.lt_add_one_of_le (Nat.le_add_right 1 m)⟩)
    have : Mono (Canon.SimplicialSpace.frontIncl 1 m) :=
      SimplexCategory.mono_iff_injective.2 fun i j h ↦ Fin.ext (congrArg Fin.val h :)
    have : Mono (Canon.SimplicialSpace.backIncl 1 m) :=
      SimplexCategory.mono_iff_injective.2 fun i j h ↦
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val h :))
    have : Mono f := Canon.mono_stdSimplexMap _
    have : Mono b := Canon.mono_stdSimplexMap _
    have : Mono o := ⟨fun g h _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext g h⟩
    have bic : SSet.Subcomplex.BicartSq (SSet.Subcomplex.range o) (SSet.Subcomplex.range f)
        (SSet.Subcomplex.range b) (SSet.Subcomplex.range f ⊔ SSet.Subcomplex.range b) := by
      refine { sup_eq := rfl, inf_eq := ?_ }
      ext l x
      constructor
      · rintro ⟨⟨y, hy⟩, z, hz⟩
        refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
          SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_)))⟩
        have h₁ := congrArg (fun t ↦ ((SSet.stdSimplex.objEquiv t).toOrderHom i : ℕ)) hy
        have h₂ := congrArg (fun t ↦ ((SSet.stdSimplex.objEquiv t).toOrderHom i : ℕ)) hz
        have h₃ : (((SSet.stdSimplex.objEquiv y).toOrderHom i : Fin 2) : ℕ) < 2 := Fin.isLt _
        change ((SSet.stdSimplex.objEquiv y).toOrderHom i : ℕ) = _ at h₁
        change 1 + ((SSet.stdSimplex.objEquiv z).toOrderHom i : ℕ) = _ at h₂
        change 1 = ((SSet.stdSimplex.objEquiv x).toOrderHom i : ℕ)
        omega
      · rintro ⟨z, hz⟩
        refine ⟨⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 1), ?_⟩,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), ?_⟩ <;>
        · rw [← hz]
          refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_)))
          rfl
    have hS := of_isPushout (X := X) hF bic.isPushout
      (of_iso (asIso (SSet.Subcomplex.toRange o)) (of_point hX))
      (of_iso (asIso (SSet.Subcomplex.toRange f)) (of_interval hF hX))
      (of_iso (asIso (SSet.Subcomplex.toRange b)) ih)
    refine of_innerAnodyne hF hX (Canon.SimplicialSpace.innerAnodyne_spine 1 m) (fun x ↦ ?_) hS
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    by_cases hi : i.val ≤ 1
    · exact ⟨⟨SSet.stdSimplex.obj₀Equiv.symm i,
      Or.inl ⟨SSet.stdSimplex.obj₀Equiv.symm ⟨i.val, Nat.lt_succ_of_le hi⟩,
        SSet.stdSimplex.obj₀Equiv.injective (Fin.ext rfl)⟩⟩, rfl⟩
    · exact ⟨⟨SSet.stdSimplex.obj₀Equiv.symm i,
      Or.inr ⟨SSet.stdSimplex.obj₀Equiv.symm ⟨i.val - 1, by omega⟩,
        SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (show 1 + (i.val - 1) = i.val by omega))⟩⟩,
        rfl⟩

end HigherFusion.Prism
