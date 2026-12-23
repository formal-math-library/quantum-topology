/-
Paths of maps into a fibrant diagram with prescribed restriction or prescribed ends.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.FibrantHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.HigherCat.UnderlyingSegal

/-!
# Relative paths and homotopy fibre products of fibrant diagrams

An edge of a mapping space is a family of paths in the values of the target. So a map in the class
of its composite with a retraction is joined to it by paths constant on the retract, and paths on
the source of a levelwise trivial cofibration extend with any prescribed ends. Hence the levelwise
homotopy fibre product of fibrant diagrams is fibrant.

## Main results

* `FusionFieldTheory.exists_paths_retraction`: **paths constant on a retract.**
* `FusionFieldTheory.exists_paths_extension`: paths with prescribed ends.
* `FusionFieldTheory.isInjectivelyFibrant_hoPullbackFunctor`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FusionFieldTheory

/-- Two edges with one end and one image give an edge between their starts over a degenerate
edge. -/
theorem exists_edge_over_degenerate {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (e e' : E _⦋1⦌) (he : E.δ 0 e = E.δ 0 e') (h : p.app _ e' = p.app _ e) :
    ∃ f : E _⦋1⦌, E.δ 1 f = E.δ 1 e ∧ E.δ 0 f = E.δ 1 e' ∧
      p.app _ f = B.σ 0 (p.app _ (E.δ 1 e)) := by
  let f : ∀ (k : Fin 3) (_ : k ≠ 2), (Δ[1] : SSet.{u}) ⟶ E := fun k _ ↦
    if k = 1 then SSet.yonedaEquiv.symm e else SSet.yonedaEquiv.symm e'
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [f] at hj hk hjk ⊢
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, he]
  have : HasLiftingProperty (Λ[2, 2] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι p :=
    SSet.anodyneExtensions.horn_ι 2 p ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  let b := p.app _ e
  have sq : CommSq hf.desc (Λ[2, 2] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι p
      (SSet.yonedaEquiv.symm (B.σ (0 : Fin 2) b)) :=
    ⟨SSet.horn.hom_ext' fun k hk ↦ SSet.yonedaEquiv.injective (by
      rw [SSet.horn.IsCompatible.ι_desc_assoc, SSet.horn.ι_ι_assoc,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      fin_cases k
      · simpa [f, b, h] using
          (ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := (0 : Fin 2))) b).symm
      · simpa [f, b] using
          (ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := (0 : Fin 2))) b).symm
      · exact absurd rfl hk)⟩
  let t := SSet.yonedaEquiv sq.lift
  have ht : ∀ k hk, E.δ k t = SSet.yonedaEquiv (f k hk) := fun k hk ↦ by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι (2 : Fin 3) k hk, Category.assoc,
      sq.fac_left, SSet.horn.IsCompatible.ι_desc]
  have h0 : E.δ (0 : Fin 3) t = e' := by simpa [f] using ht 0 (by decide)
  have h1 : E.δ (1 : Fin 3) t = e := by simpa [f] using ht 1 (by decide)
  have hp : p.app _ t = B.σ (0 : Fin 2) b := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨E.δ 2 t, ?_, ?_, ?_⟩
  · rw [← h1]
    exact (ConcreteCategory.congr_hom (E.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
      t)
  · rw [← h0]
    exact (ConcreteCategory.congr_hom (E.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (Fin.zero_le _)) t)
  · have n₂ : p.app _ (E.δ (2 : Fin 3) t) = B.δ (2 : Fin 3) (p.app _ t) :=
      ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (2 : Fin 3)).op) t
    have n₁ : p.app _ (E.δ (1 : Fin 2) e) = B.δ (1 : Fin 2) b :=
      ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
    rw [n₂, hp, n₁]
    exact ConcreteCategory.congr_hom
      (B.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) b

variable {J : Type} [SmallCategory J] {A B Y : J ⥤ SSet.{u}}

/-- A homotopy of maps of diagrams as a family of paths. -/
def pathsOf (H : B ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Y) : B ⟶ Canon.pathDiagram Y where
  app j := curry ((β_ (Δ[1] : SSet.{u}) (B.obj j)).hom ≫ H.app j)
  naturality _ _ b := (curry_natural_left _ _).symm.trans ((congrArg curry
    ((BraidedCategory.braiding_naturality_right_assoc _ (B.map b) _).trans
      ((congrArg (_ ≫ ·) (H.naturality b)).trans (Category.assoc _ _ _).symm))).trans
        (curry_natural_right _ _))

/-- The ends of the paths of a homotopy. -/
theorem pathsOf_eval (H : B ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Y) (e : Fin 2) (j : J) :
    (pathsOf H ≫ Canon.pathDiagram.eval Y e).app j =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ H.app j := by
  refine (Canon.comp_evalVertex _ _).trans ?_
  rw [pathsOf, uncurry_curry, ← Category.assoc]
  exact congrArg (· ≫ H.app j) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The paths of an edge of a mapping space. -/
def edgePaths (e : (Canon.mapSpace B Y) _⦋1⦌) : B ⟶ Canon.pathDiagram Y :=
  pathsOf (Canon.mapSpace.homEquiv (SSet.yonedaEquiv.symm e))

/-- The ends of the paths of an edge are its vertices. -/
theorem edgePaths_eval (e : (Canon.mapSpace B Y) _⦋1⦌) (v i : Fin 2) (hvi : v ≠ i) (w : B ⟶ Y)
    (h : (Canon.mapSpace B Y).δ i e = Canon.mapSpace.ofHom w) :
    edgePaths e ≫ Canon.pathDiagram.eval Y v = w := by
  refine NatTrans.ext (funext fun j ↦ (pathsOf_eval _ v j).trans ?_)
  have : IsSplitEpi (fst (B.obj j) (Δ[0] : SSet.{u})) :=
    ⟨⟨⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
      CartesianMonoidalCategory.lift_fst _ _⟩⟩⟩
  refine (cancel_epi (fst (B.obj j) (Δ[0] : SSet.{u}))).1 ?_
  have key := (Canon.δ_comp_homEquiv_symm_eq_ofHom_iff
    (Canon.mapSpace.homEquiv (SSet.yonedaEquiv.symm e)) w i).1
      (by rw [Equiv.symm_apply_apply, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h]) j
  refine Eq.trans ?_ key
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  fin_cases v <;> fin_cases i
  · exact absurd rfl hvi
  · exact (Canon.fst_comp_ι _).1
  · exact (Canon.fst_comp_ι _).2
  · exact absurd rfl hvi

/-- Restriction of the paths of an edge. -/
theorem comp_edgePaths (j : A ⟶ B) (e : (Canon.mapSpace B Y) _⦋1⦌) :
    j ≫ edgePaths e = edgePaths ((Canon.mapSpace.precomp j Y).app _ e) := by
  refine NatTrans.ext (funext fun x ↦ (curry_natural_left _ _).symm.trans (congrArg curry ?_))
  rw [BraidedCategory.braiding_naturality_right_assoc]
  refine congrArg (_ ≫ ·) (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  rfl

/-- The paths of a degenerate edge are constant. -/
theorem edgePaths_degenerate (φ : B ⟶ Y) :
    edgePaths ((Canon.mapSpace B Y).σ (0 : Fin 1) (Canon.mapSpace.ofHom φ)) =
      φ ≫ constPaths Y := by
  refine NatTrans.ext (funext fun j ↦ Eq.trans ?_ (curry_natural_left _ _))
  refine congrArg curry (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  rfl

/-- A family of paths as a homotopy of maps of diagrams. -/
def homotopyOf (q : B ⟶ Canon.pathDiagram Y) : B ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Y where
  app j := (β_ (B.obj j) Δ[1]).hom ≫ uncurry (q.app j)
  naturality j j' b := by
    change B.map b ▷ _ ≫ _ ≫ _ = _
    rw [BraidedCategory.braiding_naturality_left_assoc, Category.assoc,
      ← uncurry_natural_left, ← uncurry_natural_right]
    exact congrArg (_ ≫ uncurry ·) (q.naturality b)

/-- The paths of the homotopy of a family of paths are the family. -/
theorem pathsOf_homotopyOf (q : B ⟶ Canon.pathDiagram Y) : pathsOf (homotopyOf q) = q :=
  NatTrans.ext (funext fun j ↦ by
    simp only [pathsOf, homotopyOf, SymmetricCategory.symmetry_assoc, curry_uncurry])

/-- The ends of the homotopy of a family of paths are those of the family. -/
theorem homotopyOf_vertex (q : B ⟶ Canon.pathDiagram Y) (e : Fin 2) (j : J) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ (homotopyOf q).app j =
      (q ≫ Canon.pathDiagram.eval Y e).app j := by
  rw [← pathsOf_eval (homotopyOf q) e j, pathsOf_homotopyOf]

/-- Homotopies of families of paths restrict with them. -/
theorem whiskerRight_homotopyOf (i : A ⟶ B) (q : B ⟶ Canon.pathDiagram Y) (j : J) :
    i.app j ▷ Δ[1] ≫ (homotopyOf q).app j = (homotopyOf (i ≫ q)).app j :=
  ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ uncurry (q.app j))
    (BraidedCategory.braiding_naturality_left _ _)).trans (Category.assoc _ _ _))).trans
      (congrArg (_ ≫ ·) (uncurry_natural_left _ _).symm)

/-- The homotopy of constant paths is constant. -/
theorem homotopyOf_constPaths (φ : B ⟶ Y) (j : J) :
    (homotopyOf (φ ≫ constPaths Y)).app j = fst _ _ ≫ φ.app j := by
  change (β_ _ _).hom ≫ uncurry (φ.app j ≫ curry (snd _ _)) = _
  rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
    ← Category.assoc]
  exact congrArg (· ≫ φ.app j) (CartesianMonoidalCategory.braiding_hom_snd _ _)

/-- Every family of paths is one of an edge. -/
theorem edgePaths_surjective (q : B ⟶ Canon.pathDiagram Y) :
    ∃ e : (Canon.mapSpace B Y) _⦋1⦌, edgePaths e = q :=
  ⟨SSet.yonedaEquiv (Canon.mapSpace.homEquiv.symm (homotopyOf q)), by
    simp only [edgePaths, Equiv.symm_apply_apply, Equiv.apply_symm_apply, pathsOf_homotopyOf]⟩

/-- **Paths constant on a retract.** A map in the class of its composite with a retraction is
joined to it by paths which are constant on the retract. -/
theorem exists_paths_retraction (hY : Canon.IsInjectivelyFibrant Y) (j : A ⟶ B) [Mono j]
    (r : B ⟶ A) (hr : j ≫ r = 𝟙 A) (f : B ⟶ Y) (φ : A ⟶ Y) (hf : j ≫ f = φ)
    (h : SameClass f (r ≫ φ)) :
    ∃ q : B ⟶ Canon.pathDiagram Y, q ≫ Canon.pathDiagram.eval Y 0 = f ∧
      q ≫ Canon.pathDiagram.eval Y 1 = r ≫ φ ∧ j ≫ q = φ ≫ constPaths Y := by
  have := Canon.mapSpace.kanComplex (X := B) hY
  have := Canon.mapSpace.fibration_precomp j hY
  obtain ⟨ε⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  let p := Canon.mapSpace.precomp j Y
  let s := Canon.mapSpace.precomp r Y
  have hps : s ≫ p = 𝟙 _ := by
    rw [← Canon.mapSpace.precomp_comp, hr, Canon.mapSpace.precomp_id]
  have e₀ : (Canon.mapSpace B Y).δ 0 (s.app _ (p.app _ ε.edge)) =
      Canon.mapSpace.ofHom (r ≫ φ) := by
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ε.tgt_eq,
      Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom, ← Category.assoc j, hr,
      Category.id_comp]
  have e₁ : (Canon.mapSpace B Y).δ 1 (s.app _ (p.app _ ε.edge)) =
      Canon.mapSpace.ofHom (r ≫ φ) := by
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ε.src_eq,
      Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom, hf]
  obtain ⟨e, h₁, h₀, he⟩ := exists_edge_over_degenerate p ε.edge (s.app _ (p.app _ ε.edge))
    (ε.tgt_eq.trans e₀.symm)
    (congrArg (fun t => t.app (op ⦋1⦌) (p.app _ ε.edge)) hps)
  refine ⟨edgePaths e, edgePaths_eval e 0 1 (by decide) f (h₁.trans ε.src_eq),
    edgePaths_eval e 1 0 (by decide) _ (h₀.trans e₁), ?_⟩
  rw [comp_edgePaths, he, ε.src_eq, Canon.mapSpace.precomp_ofHom, hf]
  exact edgePaths_degenerate φ

/-- **Paths with prescribed ends** extend along levelwise trivial cofibrations. -/
theorem exists_paths_extension (hY : Canon.IsInjectivelyFibrant Y) (i : A ⟶ B) [Mono i]
    (hi : Canon.IsLevelwiseWeakEquivalence i) (u : A ⟶ Canon.pathDiagram Y) (w : Fin 2 → (B ⟶ Y))
    (hw : ∀ v, u ≫ Canon.pathDiagram.eval Y v = i ≫ w v) :
    ∃ q : B ⟶ Canon.pathDiagram Y, i ≫ q = u ∧
      ∀ v, q ≫ Canon.pathDiagram.eval Y v = w v := by
  obtain ⟨ε, rfl⟩ := edgePaths_surjective u
  obtain ⟨φ, hφ⟩ := Canon.BoundaryColimit.exists_desc_one (fun k : Fin 2 ↦
    SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom (w k.rev)))
  have hε : ∀ k : Fin 2,
      (Canon.mapSpace A Y).δ k ε = Canon.mapSpace.ofHom (i ≫ w k.rev) := fun k ↦ by
    obtain ⟨d, hd⟩ := Canon.mapSpace.ofHom_surjective ((Canon.mapSpace A Y).δ k ε)
    rw [← hd, ← hw, edgePaths_eval ε k.rev k (by fin_cases k <;> decide) d hd.symm]
  have sq : CommSq φ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (Canon.mapSpace.precomp i Y)
      (SSet.yonedaEquiv.symm ε) := ⟨SSet.boundary.hom_ext fun k ↦ by
    rw [← Category.assoc, hφ, ← Category.assoc, SSet.boundary.ι_ι, SSet.yonedaEquiv_symm_comp,
      Canon.mapSpace.precomp_ofHom, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hε]⟩
  have := Canon.mapSpace.rlp_precomp_of_isLevelwiseWeakEquivalence i hi hY
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
  let e := SSet.yonedaEquiv sq.lift
  refine ⟨edgePaths e, ?_, fun v ↦ edgePaths_eval e v v.rev (by fin_cases v <;> decide) _ ?_⟩
  · rw [comp_edgePaths, ← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, sq.fac_left,
      hφ, Equiv.apply_symm_apply, Fin.rev_rev]

section HoPullback

variable {F G H : J ⥤ SSet.{u}} {f : F ⟶ H} {g : G ⟶ H}

/-- The paths of a levelwise homotopy fibre product. -/
def hoPullbackPaths (f : F ⟶ H) (g : G ⟶ H) :
    HigherCat.hoPullbackFunctor f g ⟶ Canon.pathDiagram H where
  app j := HigherCat.hoPullback.path (f.app j) (g.app j)
  naturality _ _ φ := HigherCat.hoPullback.map_path _ _ _ (f.naturality φ).symm
    (g.naturality φ).symm

/-- A map into a levelwise homotopy fibre product given by its three parts. -/
def hoPullbackMk (a : A ⟶ F) (b : A ⟶ G) (q : A ⟶ Canon.pathDiagram H)
    (h₀ : q ≫ Canon.pathDiagram.eval H 0 = a ≫ f)
    (h₁ : q ≫ Canon.pathDiagram.eval H 1 = b ≫ g) :
    A ⟶ HigherCat.hoPullbackFunctor f g where
  app j := HigherCat.hoPullback.mk (a.app j) (b.app j) (q.app j)
    (NatTrans.congr_app h₀ j).symm (NatTrans.congr_app h₁ j).symm
  naturality j j' φ := by
    refine HigherCat.hoPullback.hom_ext ?_ ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (HigherCat.hoPullback.mk_fst _ _ _ _ _))).trans ((a.naturality φ).trans ?_)
      exact (congrArg (· ≫ _) (HigherCat.hoPullback.mk_fst _ _ _ _ _)).symm.trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (HigherCat.hoPullback.map_fst _ _ _ (f.naturality φ).symm
            (g.naturality φ).symm).symm).trans
            (Category.assoc _ _ _).symm))
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (HigherCat.hoPullback.mk_snd _ _ _ _ _))).trans ((b.naturality φ).trans ?_)
      exact (congrArg (· ≫ _) (HigherCat.hoPullback.mk_snd _ _ _ _ _)).symm.trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (HigherCat.hoPullback.map_snd _ _ _ (f.naturality φ).symm
            (g.naturality φ).symm).symm).trans
            (Category.assoc _ _ _).symm))
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (HigherCat.hoPullback.mk_path _ _ _ _ _))).trans ((q.naturality φ).trans ?_)
      exact (congrArg (· ≫ _) (HigherCat.hoPullback.mk_path _ _ _ _ _)).symm.trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (HigherCat.hoPullback.map_path _ _ _ (f.naturality φ).symm
            (g.naturality φ).symm).symm).trans
            (Category.assoc _ _ _).symm))

variable (a : A ⟶ F) (b : A ⟶ G) (q : A ⟶ Canon.pathDiagram H)
  (h₀ : q ≫ Canon.pathDiagram.eval H 0 = a ≫ f) (h₁ : q ≫ Canon.pathDiagram.eval H 1 = b ≫ g)

/-- The first part of a map given by its three parts. -/
theorem hoPullbackMk_fst :
    hoPullbackMk a b q h₀ h₁ ≫ HigherCat.hoPullbackFunctor.fst f g = a :=
  NatTrans.ext (funext fun j ↦ HigherCat.hoPullback.mk_fst _ _ _ (NatTrans.congr_app h₀ j).symm
    (NatTrans.congr_app h₁ j).symm)

/-- The second part of a map given by its three parts. -/
theorem hoPullbackMk_snd :
    hoPullbackMk a b q h₀ h₁ ≫ HigherCat.hoPullbackFunctor.snd f g = b :=
  NatTrans.ext (funext fun j ↦ HigherCat.hoPullback.mk_snd _ _ _ (NatTrans.congr_app h₀ j).symm
    (NatTrans.congr_app h₁ j).symm)

/-- The paths of a map given by its three parts. -/
theorem hoPullbackMk_path : hoPullbackMk a b q h₀ h₁ ≫ hoPullbackPaths f g = q :=
  NatTrans.ext (funext fun j ↦ HigherCat.hoPullback.mk_path _ _ _ (NatTrans.congr_app h₀ j).symm
    (NatTrans.congr_app h₁ j).symm)

/-- Maps into a levelwise homotopy fibre product with the same three parts agree. -/
theorem hoPullback_ext {u v : A ⟶ HigherCat.hoPullbackFunctor f g}
    (hf : u ≫ HigherCat.hoPullbackFunctor.fst f g = v ≫ HigherCat.hoPullbackFunctor.fst f g)
    (hg : u ≫ HigherCat.hoPullbackFunctor.snd f g = v ≫ HigherCat.hoPullbackFunctor.snd f g)
    (hp : u ≫ hoPullbackPaths f g = v ≫ hoPullbackPaths f g) : u = v :=
  NatTrans.ext (funext fun j ↦ HigherCat.hoPullback.hom_ext (NatTrans.congr_app hf j)
    (NatTrans.congr_app hg j) (NatTrans.congr_app hp j))

/-- The levelwise homotopy fibre product of fibrant diagrams is fibrant. -/
theorem isInjectivelyFibrant_hoPullbackFunctor (hF : Canon.IsInjectivelyFibrant F)
    (hG : Canon.IsInjectivelyFibrant G) (hH : Canon.IsInjectivelyFibrant H) :
    Canon.IsInjectivelyFibrant (HigherCat.hoPullbackFunctor f g) := by
  intro S T i hi hw u
  have := hi
  obtain ⟨a, ha⟩ := hF i hi hw (u ≫ HigherCat.hoPullbackFunctor.fst f g)
  obtain ⟨b, hb⟩ := hG i hi hw (u ≫ HigherCat.hoPullbackFunctor.snd f g)
  obtain ⟨q, hq, he⟩ := exists_paths_extension hH i hw (u ≫ hoPullbackPaths f g) ![a ≫ f, b ≫ g]
    (fun v ↦ by
      rw [Category.assoc]
      fin_cases v
      · refine Eq.trans (congrArg (u ≫ ·) (NatTrans.ext (funext fun j ↦
          (HigherCat.hoPullback.condition₀ (f.app j) (g.app j)).symm) :
            hoPullbackPaths f g ≫ Canon.pathDiagram.eval H 0 =
              HigherCat.hoPullbackFunctor.fst f g ≫ f)) ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ha.symm).trans
          (Category.assoc _ _ _))
      · refine Eq.trans (congrArg (u ≫ ·) (NatTrans.ext (funext fun j ↦
          (HigherCat.hoPullback.condition₁ (f.app j) (g.app j)).symm) :
            hoPullbackPaths f g ≫ Canon.pathDiagram.eval H 1 =
              HigherCat.hoPullbackFunctor.snd f g ≫ g)) ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hb.symm).trans
          (Category.assoc _ _ _)))
  have h₀ : q ≫ Canon.pathDiagram.eval H 0 = a ≫ f := he 0
  have h₁ : q ≫ Canon.pathDiagram.eval H 1 = b ≫ g := he 1
  refine ⟨hoPullbackMk a b q h₀ h₁, hoPullback_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, hoPullbackMk_fst, ha]
  · rw [Category.assoc, hoPullbackMk_snd, hb]
  · rw [Category.assoc, hoPullbackMk_path, hq]

end HoPullback

end FusionFieldTheory
