/-
Maps into homotopy fibres which agree on a part where maps to the base are detected.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ResolvedCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SumFibres
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibreComparison

/-!
# Maps into homotopy fibres, relative to a part

Let a part of a source detect maps into a fibrant base, and let two maps into a homotopy fibre
over a point of the base agree on the part. If their first parts are in one component of the maps
which are fixed on the part, then the two maps are homotopic: the paths to the point are unique
relative to the part.

## Main results

* `FusionFieldTheory.isInjectiveFibration_pathEnds`: the ends of paths.
* `FusionFieldTheory.CosliceTwo.sameClass_of_fibre`: **the paths are unique.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)
open SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {A W F H : J ⥤ SSet.{0}}

/-- Restriction and composition of mapping spaces commute. -/
theorem precomp_postcomp (i : A ⟶ W) {X Y : J ⥤ SSet.{0}} (g : X ⟶ Y) :
    Canon.mapSpace.precomp i X ≫ Canon.mapSpace.postcomp A g =
      Canon.mapSpace.postcomp W g ≫ Canon.mapSpace.precomp i Y := by
  rfl

/-- Mapping spaces into a product of two diagrams are products. -/
theorem isIso_mapSpace_lift_postcomp (X F G : J ⥤ SSet.{0}) :
    IsIso (lift (Canon.mapSpace.postcomp X (fst F G)) (Canon.mapSpace.postcomp X (snd F G))) := by
  have : ∀ l, IsIso ((lift (Canon.mapSpace.postcomp X (fst F G))
      (Canon.mapSpace.postcomp X (snd F G))).app l) := fun l ↦ by
    rw [isIso_iff_bijective]
    exact ⟨fun φ ψ h ↦ CartesianMonoidalCategory.hom_ext _ _ (congrArg Prod.fst h)
      (congrArg Prod.snd h), fun p ↦ ⟨lift p.1 p.2, Prod.ext
        (CartesianMonoidalCategory.lift_fst p.1 p.2) (CartesianMonoidalCategory.lift_snd p.1 p.2)⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- A part detecting maps into a fibrant diagram detects pairs of them. -/
theorem isWeakEquivalence_precomp_tensor (i : A ⟶ W)
    (hi : Canon.IsWeakEquivalence (Canon.mapSpace.precomp i H)) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp i (H ⊗ H)) := by
  have := isIso_mapSpace_lift_postcomp A H H
  have := isIso_mapSpace_lift_postcomp W H H
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
    (lift (Canon.mapSpace.postcomp A (fst H H)) (Canon.mapSpace.postcomp A (snd H H))))).1 ?_
  have e : Canon.mapSpace.precomp i (H ⊗ H) ≫ lift (Canon.mapSpace.postcomp A (fst H H))
        (Canon.mapSpace.postcomp A (snd H H)) =
      lift (Canon.mapSpace.postcomp W (fst H H)) (Canon.mapSpace.postcomp W (snd H H)) ≫
        (Canon.mapSpace.precomp i H ⊗ₘ Canon.mapSpace.precomp i H) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_map,
      precomp_postcomp, precomp_postcomp]
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (hi.tensorHom hi)

/-- A part detecting maps into a fibrant diagram detects paths of it. -/
theorem isWeakEquivalence_precomp_pathDiagram (hH : Canon.IsInjectivelyFibrant H)
    (hP : Canon.IsInjectivelyFibrant (Canon.pathDiagram H)) (i : A ⟶ W)
    (hi : Canon.IsWeakEquivalence (Canon.mapSpace.precomp i H)) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp i (Canon.pathDiagram H)) := by
  have hw : Canon.IsLevelwiseWeakEquivalence (Canon.pathDiagram.eval H 0) := fun j ↦
    Canon.pathDiagram.isLevelwiseWeakEquivalence_eval (fun j ↦ hH.kanComplex_obj j) 0 j
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hw hP hH A)).1 ?_
  rw [precomp_postcomp]
  exact (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hw hP hH W).comp hi

/-- The two ends of the paths of a fibrant diagram form an injective fibration. -/
theorem isInjectiveFibration_pathEnds (hH : Canon.IsInjectivelyFibrant H) :
    Canon.IsInjectiveFibration
      (lift (Canon.pathDiagram.eval H 0) (Canon.pathDiagram.eval H 1)) := by
  intro S T i hi hw
  have := hi
  refine ⟨fun {u w} sq ↦ ?_⟩
  obtain ⟨q, hq, he⟩ := exists_paths_extension hH i hw u ![w ≫ fst _ _, w ≫ snd _ _] fun v ↦ by
    fin_cases v
    · simpa [CartesianMonoidalCategory.comp_lift] using congrArg (· ≫ fst _ _) sq.w
    · simpa [CartesianMonoidalCategory.comp_lift] using congrArg (· ≫ snd _ _) sq.w
  refine ⟨⟨⟨q, hq, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩⟩
  · simpa using he 0
  · simpa using he 1

namespace CosliceTwo

section Spaces

variable {M N P C M' N' P' C' : SSet.{0}} {p : M ⟶ N} {a : M ⟶ P} {φ : N ⟶ C} {E : P ⟶ C}
  {p' : M' ⟶ N'} {a' : M' ⟶ P'} {φ' : N' ⟶ C'} {E' : P' ⟶ C'} {R : M ⟶ M'} {R₁ : N ⟶ N'}
  {RP : P ⟶ P'} {RC : C ⟶ C'}

/-- Homotopy fibres of base changes of a map inject on components into those of its restriction
when restriction is a weak equivalence on source and target of that map. -/
theorem injective_mapπ₀_fibre [SSet.KanComplex M] [SSet.KanComplex N] [SSet.KanComplex P]
    [SSet.KanComplex C] [SSet.KanComplex P'] [SSet.KanComplex C'] [Fibration E]
    (sq : IsPullback p a φ E) (hR : R ≫ p' = p ≫ R₁) (ha : R ≫ a' = a ≫ RP)
    (hφ : R₁ ≫ φ' = φ ≫ RC) (hE : RP ≫ E' = E ≫ RC) (hp' : p' ≫ φ' = a' ≫ E')
    (hP : IsWeakEquivalence RP) (hC : IsWeakEquivalence RC) (ξ : N _⦋0⦌) :
    Function.Injective (SSet.mapπ₀ (hoPullback.map (f := p) (g := (SSet.const ξ : Δ[0] ⟶ N))
      (f' := p') (g' := (SSet.const (R₁.app (op ⦋0⦌) ξ) : Δ[0] ⟶ N')) R (𝟙 _) R₁ hR.symm
      (by rw [SSet.const_comp, Category.id_comp]))) := by
  have := kanComplex_stdSimplex_zero.{0}
  let η := R₁.app (op ⦋0⦌) ξ
  let ψ := hoPullback.map (f := p) (g := (SSet.const ξ : Δ[0] ⟶ N)) (f' := E)
    (g' := (SSet.const ξ : Δ[0] ⟶ N) ≫ φ) a (𝟙 _) φ sq.w (Category.id_comp _).symm
  let ψ' := hoPullback.map (f := p') (g := (SSet.const η : Δ[0] ⟶ N')) (f' := E')
    (g' := (SSet.const η : Δ[0] ⟶ N') ≫ φ') a' (𝟙 _) φ' hp' (Category.id_comp _).symm
  have hψ : IsWeakEquivalence ψ := by
    have hL : IsWeakEquivalence (hoPullback.lift sq.flip.w) :=
      isWeakEquivalence_hoPullback_lift_of_fibration_fst sq.flip
    exact BraidedDualizability.FramedPart.isWeakEquivalence_fibre_of_isWeakEquivalence_lift hL
      (SSet.const ξ) ((SSet.const ξ : Δ[0] ⟶ N) ≫ φ) sq.w (Category.id_comp _).symm
  have hr : IsWeakEquivalence (hoPullback.map (f := E) (g := (SSet.const ξ : Δ[0] ⟶ N) ≫ φ)
      (f' := E') (g' := (SSet.const η : Δ[0] ⟶ N') ≫ φ') RP (𝟙 _) RC hE.symm
      (by rw [Category.id_comp, Category.assoc, ← hφ, ← Category.assoc, SSet.const_comp])) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hP (isWeakEquivalence_id _) hC _ _
  intro c c' h
  refine (hψ.comp hr).bijective_mapπ₀.1 ?_
  have e : ψ ≫ hoPullback.map (f := E) (g := (SSet.const ξ : Δ[0] ⟶ N) ≫ φ) (f' := E')
      (g' := (SSet.const η : Δ[0] ⟶ N') ≫ φ') RP (𝟙 _) RC hE.symm
      (by rw [Category.id_comp, Category.assoc, ← hφ, ← Category.assoc, SSet.const_comp]) =
      hoPullback.map R (𝟙 _) R₁ hR.symm (by rw [SSet.const_comp, Category.id_comp]) ≫ ψ' := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ ha.symm rfl hφ.symm
  rw [e, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, h]

/-- **An edge over a map which is degenerate on a part** joins vertices agreeing on the part when
the fibres inject. -/
theorem π₀_mk_eq_of_fibre [SSet.KanComplex N'] [Fibration p] (hR : R ≫ p' = p ≫ R₁)
    {v v' : M _⦋0⦌} (hv : R.app (op ⦋0⦌) v = R.app (op ⦋0⦌) v')
    (k : SSet.Edge (p.app (op ⦋0⦌) v) (p.app (op ⦋0⦌) v'))
    (hk : R₁.app (op ⦋1⦌) k.edge = N'.σ 0 (R₁.app (op ⦋0⦌) (p.app (op ⦋0⦌) v')))
    (hT : Function.Injective (SSet.mapπ₀ (hoPullback.map (f := p)
      (g := (SSet.const (p.app (op ⦋0⦌) v') : Δ[0] ⟶ N)) (f' := p')
      (g' := (SSet.const (R₁.app (op ⦋0⦌) (p.app (op ⦋0⦌) v')) : Δ[0] ⟶ N')) R (𝟙 _) R₁ hR.symm
      (by rw [SSet.const_comp, Category.id_comp])))) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  obtain ⟨l, hl₁, hlp⟩ := exists_edge_lift p k.edge v k.src_eq.symm
  have hv₁ : p.app (op ⦋0⦌) (M.δ 0 l) = p.app (op ⦋0⦌) v' := by
    rw [SSet.δ_naturality_apply, hlp, k.tgt_eq]
  refine (SSet.π₀.sound (SSet.Edge.mk l hl₁ rfl)).trans ?_
  have h₀ : ∀ w, p'.app (op ⦋0⦌) (R.app (op ⦋0⦌) w) = R₁.app (op ⦋0⦌) (p.app (op ⦋0⦌) w) :=
    fun w ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) w
  have hη : p'.app (op ⦋0⦌) (R.app (op ⦋0⦌) v) =
      R₁.app (op ⦋0⦌) (p.app (op ⦋0⦌) v') := by rw [hv, h₀]
  suffices hs : SSet.π₀.mk (strictVertex p (M.δ 0 l) hv₁) =
      SSet.π₀.mk (strictVertex p v' rfl) by
    have := congrArg (SSet.mapπ₀ (hoPullback.fst p
      (SSet.const (p.app (op ⦋0⦌) v') : Δ[0] ⟶ N))) hs
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    simpa [strictVertex, ← SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using this
  refine hT ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, map_strictVertex R R₁ hR.symm _ _ hv₁ (by rw [h₀, hv₁]),
    map_strictVertex R R₁ hR.symm _ _ rfl (by rw [h₀])]
  obtain ⟨hy, e⟩ := Colour.π₀_mk_strictVertex_of_edge p'
    ((SSet.Edge.mk l hl₁ rfl : SSet.Edge v (M.δ 0 l)).map R)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋1⦌)) l).trans
      (by rw [NatTrans.comp_app_apply, hlp, hk, hη]))
  have key : ∀ {m : N' _⦋0⦌} (hm : p'.app (op ⦋0⦌) (R.app (op ⦋0⦌) v) = m),
      SSet.π₀.mk (strictVertex p' (R.app (op ⦋0⦌) v) hm) =
        SSet.π₀.mk (strictVertex p' (R.app (op ⦋0⦌) (M.δ 0 l)) (hy.trans hm)) := by
    rintro _ rfl
    exact e
  rw [← key hη]
  exact congrArg SSet.π₀.mk (strictVertex_congr_point p' hv hη (by rw [h₀]))

/-- Images of edges over degenerate ones are over degenerate ones. -/
theorem app_map_edge {S T S' T' : SSet.{0}} {r : S ⟶ S'} {r' : T ⟶ T'} {q : S ⟶ T}
    {q' : S' ⟶ T'} (w : r ≫ q' = q ≫ r') {x y : S _⦋0⦌} (K : SSet.Edge x y) {m : S' _⦋0⦌}
    (hK : r.app (op ⦋1⦌) K.edge = S'.σ 0 m) {x' y' : T _⦋0⦌} (h₀ : q.app (op ⦋0⦌) x = x')
    (h₁ : q.app (op ⦋0⦌) y = y') :
    r'.app (op ⦋1⦌) ((K.map q).ofEq h₀ h₁).edge = T'.σ 0 (q'.app (op ⦋0⦌) m) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app w.symm (op ⦋1⦌)) K.edge).trans ?_
  rw [NatTrans.comp_app_apply, hK, SSet.σ_naturality_apply]

end Spaces

/-- **Maps into a base change of an injective fibration** agreeing on a part, over a homotopy of
their projections fixed on the part, are homotopic, when the part detects maps into source and
target of the fibration. -/
theorem sameClass_of_pullback {X N P C : J ⥤ SSet.{0}} {e : X ⟶ N} {a : X ⟶ P} {φ : N ⟶ C}
    {E : P ⟶ C} (sq : IsPullback e a φ E) (hE : Canon.IsInjectiveFibration E)
    (hX : Canon.IsInjectivelyFibrant X) (hN : Canon.IsInjectivelyFibrant N)
    (hP : Canon.IsInjectivelyFibrant P) (hC : Canon.IsInjectivelyFibrant C) (i : A ⟶ W)
    (hiP : Canon.IsWeakEquivalence (Canon.mapSpace.precomp i P))
    (hiC : Canon.IsWeakEquivalence (Canon.mapSpace.precomp i C)) {v v' : W ⟶ X}
    (hv : i ≫ v = i ≫ v')
    (k : SSet.Edge (Canon.mapSpace.ofHom (v ≫ e)) (Canon.mapSpace.ofHom (v' ≫ e)))
    (hk : (Canon.mapSpace.precomp i N).app (op ⦋1⦌) k.edge =
      (Canon.mapSpace A N).σ 0 (Canon.mapSpace.ofHom (i ≫ v' ≫ e))) :
    SameClass v v' := by
  have := Canon.mapSpace.kanComplex (X := W) hX
  have := Canon.mapSpace.kanComplex (X := A) hN
  have := Canon.mapSpace.kanComplex (X := W) hN
  have := Canon.mapSpace.kanComplex (X := W) hP
  have := Canon.mapSpace.kanComplex (X := A) hP
  have := Canon.mapSpace.kanComplex (X := W) hC
  have := Canon.mapSpace.kanComplex (X := A) hC
  have := hE.fibration_postcomp W
  have := (Canon.IsInjectiveFibration.of_isPullback sq.flip hE).fibration_postcomp W
  refine π₀_mk_eq_of_fibre (p := Canon.mapSpace.postcomp W e)
    (p' := Canon.mapSpace.postcomp A e) (R := Canon.mapSpace.precomp i X)
    (R₁ := Canon.mapSpace.precomp i N) (precomp_postcomp i e)
    (by rw [Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom, hv])
    (k.ofEq (Canon.mapSpace.postcomp_ofHom _ _).symm (Canon.mapSpace.postcomp_ofHom _ _).symm)
    (hk.trans (congrArg _ (by
      rw [Canon.mapSpace.postcomp_ofHom, Canon.mapSpace.precomp_ofHom]))) ?_
  refine injective_mapπ₀_fibre (a' := Canon.mapSpace.postcomp A a)
    (φ' := Canon.mapSpace.postcomp A φ) (E' := Canon.mapSpace.postcomp A E)
    (Canon.mapSpace.isPullback_postcomp sq W) (precomp_postcomp i e)
    (precomp_postcomp i a) (precomp_postcomp i φ) (precomp_postcomp i E)
    (by rw [← Canon.mapSpace.postcomp_comp, ← Canon.mapSpace.postcomp_comp, sq.w])
    ((Bridge.isWeakEquivalence_iff _).1 hiP) ((Bridge.isWeakEquivalence_iff _).1 hiC) _

variable {f : F ⟶ H} {b : 𝟙_ (J ⥤ SSet.{0}) ⟶ H}

/-- A homotopy fibre product is the fibre product of its two parts with the paths. -/
theorem isPullback_hoPullbackPaths :
    IsPullback (lift (hoPullbackFunctor.fst f b) (hoPullbackFunctor.snd f b))
      (hoPullbackPaths f b) (f ⊗ₘ b)
      (lift (Canon.pathDiagram.eval H 0) (Canon.pathDiagram.eval H 1)) := by
  refine IsPullback.of_forall_isPullback_app fun j ↦ ?_
  have sq := IsPullback.of_hasPullback
    (lift (fst (F.obj j) _ ≫ f.app j) (snd (F.obj j) _ ≫ b.app j))
    (lift (pathSpace.ev (H.obj j) 0) (pathSpace.ev (H.obj j) 1))
  refine sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp <;> rfl
  · simp [hoPullbackPaths, hoPullback.path]; rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp <;> rfl

/-- **Maps into a homotopy fibre agreeing on a part are homotopic** when their first parts are in
one component relative to the part and the part detects maps into the base. -/
theorem sameClass_of_fibre (hF : Canon.IsInjectivelyFibrant F) (hH : Canon.IsInjectivelyFibrant H)
    (i : A ⟶ W) [Mono i] (hi : Canon.IsWeakEquivalence (Canon.mapSpace.precomp i H))
    {v v' : W ⟶ hoPullbackFunctor f b} (hv : i ≫ v = i ≫ v')
    (h : SSet.π₀.mk (strictVertex (Canon.mapSpace.precomp i F)
        (r₀ := Canon.mapSpace.ofHom (i ≫ v ≫ hoPullbackFunctor.fst f b))
        (Canon.mapSpace.ofHom (v ≫ hoPullbackFunctor.fst f b))
        (Canon.mapSpace.precomp_ofHom _ _)) =
      SSet.π₀.mk (strictVertex (Canon.mapSpace.precomp i F)
        (r₀ := Canon.mapSpace.ofHom (i ≫ v ≫ hoPullbackFunctor.fst f b))
        (Canon.mapSpace.ofHom (v' ≫ hoPullbackFunctor.fst f b))
        (by rw [Canon.mapSpace.precomp_ofHom, ← Category.assoc, ← hv, Category.assoc]))) :
    SameClass v v' := by
  have hE := isInjectiveFibration_pathEnds hH
  have hone : Canon.IsInjectivelyFibrant (𝟙_ (J ⥤ SSet.{0})) := fun _ B _ _ _ _ ↦
    ⟨toUnit B, CartesianMonoidalCategory.toUnit_unique _ _⟩
  have hH₂ := Canon.isInjectivelyFibrant_tensor hH hH
  have hi₂ := isWeakEquivalence_precomp_tensor i hi
  have hiP := isWeakEquivalence_precomp_pathDiagram hH (hE.isInjectivelyFibrant hH₂) i hi
  have := Canon.mapSpace.fibration_precomp i hF
  have := Canon.mapSpace.kanComplex (X := A) hF
  have := Canon.mapSpace.kanComplex (X := W) hF
  obtain ⟨K, hK⟩ := Colour.exists_edge_over_of_strictVertex (Canon.mapSpace.precomp i F)
    (Canon.mapSpace.precomp_ofHom _ _)
    (by rw [Canon.mapSpace.precomp_ofHom, ← Category.assoc, ← hv, Category.assoc]) h
  let ι : F ⟶ F ⊗ 𝟙_ (J ⥤ SSet.{0}) := lift (𝟙 F) (toUnit F)
  have he : ∀ w : W ⟶ hoPullbackFunctor f b, (w ≫ hoPullbackFunctor.fst f b) ≫ ι =
      w ≫ lift (hoPullbackFunctor.fst f b) (hoPullbackFunctor.snd f b) := fun w ↦ by
    rw [Category.assoc]
    refine congrArg (w ≫ ·) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [ι]
    · exact CartesianMonoidalCategory.toUnit_unique _ _
  have hq : ∀ w : W ⟶ hoPullbackFunctor f b, (Canon.mapSpace.postcomp W ι).app (op ⦋0⦌)
      (Canon.mapSpace.ofHom (w ≫ hoPullbackFunctor.fst f b)) = Canon.mapSpace.ofHom
        (w ≫ lift (hoPullbackFunctor.fst f b) (hoPullbackFunctor.snd f b)) := fun w ↦ by
    rw [Canon.mapSpace.postcomp_ofHom, he]
  refine sameClass_of_pullback isPullback_hoPullbackPaths hE
    (isInjectivelyFibrant_hoPullbackFunctor hF hone hH)
    (Canon.isInjectivelyFibrant_tensor hF hone) (hE.isInjectivelyFibrant hH₂) hH₂ i hiP hi₂ hv
    ((K.map (Canon.mapSpace.postcomp W ι)).ofEq (hq v) (hq v')) ?_
  refine (app_map_edge (precomp_postcomp i ι) K hK (hq v) (hq v')).trans (congrArg _ ?_)
  rw [Canon.mapSpace.postcomp_ofHom]
  refine congrArg Canon.mapSpace.ofHom ?_
  rw [← he, ← Category.assoc i v, hv]
  simp only [Category.assoc]

end CosliceTwo

end FusionFieldTheory
