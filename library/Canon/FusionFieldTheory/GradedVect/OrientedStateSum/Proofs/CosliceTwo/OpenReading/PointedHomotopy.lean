/-
Homotopies of readings made constant at a point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativePaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ResolvedCells

/-!
# Homotopies constant at a point

A homotopy of maps of diagrams into a fibrant one may move a point along a loop. Two homotopies
with the same track at a point give one which is constant there, and paths lift along
monomorphisms from either end. So a free homotopy between a composite and a map which factors
becomes constant at a point after the second map of the composite is moved along the track; when
that map is a weak equivalence, the second diagram is first read in the middle one.

## Main results

* `FusionFieldTheory.exists_paths_lift`: paths from a map with prescribed restriction.
* `FusionFieldTheory.exists_paths_relative`: **homotopies with one track differ by a relative
  homotopy.**
* `FusionFieldTheory.exists_pointed_reading`: **readings with homotopies constant at a point.**
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {A B Y : J ⥤ SSet.{u}}

/-- An edge of a mapping space is determined by its paths. -/
theorem edgePaths_injective : Function.Injective (edgePaths (B := B) (Y := Y)) := fun _ _ h ↦
  SSet.yonedaEquiv.symm.injective (Canon.mapSpace.homEquiv.injective
    (NatTrans.ext (funext fun j ↦ (cancel_epi (β_ (Δ[1] : SSet.{u}) (B.obj j)).hom).1
      (curry_injective (NatTrans.congr_app h j)))))

/-- The faces of an edge are the ends of its paths. -/
theorem δ_eq_ofHom_edgePaths (e : (Canon.mapSpace B Y) _⦋1⦌) (v i : Fin 2) (h : v ≠ i) :
    (Canon.mapSpace B Y).δ i e =
      Canon.mapSpace.ofHom (edgePaths e ≫ Canon.pathDiagram.eval Y v) := by
  obtain ⟨d, hd⟩ := Canon.mapSpace.ofHom_surjective ((Canon.mapSpace B Y).δ i e)
  rw [edgePaths_eval e v i h d hd.symm, hd]

/-- Two maps in one component are joined by paths. -/
theorem exists_paths_of_sameClass (hY : Canon.IsInjectivelyFibrant Y) {f g : B ⟶ Y}
    (h : SameClass f g) : ∃ q : B ⟶ Canon.pathDiagram Y,
      q ≫ Canon.pathDiagram.eval Y 0 = f ∧ q ≫ Canon.pathDiagram.eval Y 1 = g := by
  have := Canon.mapSpace.kanComplex (X := B) hY
  obtain ⟨ε⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  exact ⟨edgePaths ε.edge, edgePaths_eval _ 0 1 (by decide) f ε.src_eq,
    edgePaths_eval _ 1 0 (by decide) g ε.tgt_eq⟩

/-- **Paths from a map** with a prescribed restriction along a monomorphism. -/
theorem exists_paths_lift (hY : Canon.IsInjectivelyFibrant Y) (i : A ⟶ B) [Mono i]
    (u : A ⟶ Canon.pathDiagram Y) (w : B ⟶ Y) (v : Fin 2)
    (hw : u ≫ Canon.pathDiagram.eval Y v = i ≫ w) :
    ∃ q : B ⟶ Canon.pathDiagram Y, i ≫ q = u ∧ q ≫ Canon.pathDiagram.eval Y v = w := by
  have := Canon.mapSpace.fibration_precomp i hY
  obtain ⟨ε, rfl⟩ := edgePaths_surjective u
  have hne : v ≠ v.rev := by fin_cases v <;> decide
  obtain ⟨e, he, hp⟩ := Canon.exists_lift_edge (Canon.mapSpace.precomp i Y)
    (Canon.mapSpace.ofHom w) v.rev ε
    (by rw [δ_eq_ofHom_edgePaths ε v _ hne, hw, Canon.mapSpace.precomp_ofHom])
  exact ⟨edgePaths e, by rw [comp_edgePaths, hp], edgePaths_eval e v v.rev hne w he⟩

/-- **Homotopies with one track**: two families of paths to one map with the same restriction
give paths between their starts which are constant on the source of the restriction. -/
theorem exists_paths_relative (hY : Canon.IsInjectivelyFibrant Y) (x : A ⟶ B) [Mono x]
    (q q' : B ⟶ Canon.pathDiagram Y)
    (h₁ : q ≫ Canon.pathDiagram.eval Y 1 = q' ≫ Canon.pathDiagram.eval Y 1)
    (hx : x ≫ q = x ≫ q') :
    ∃ r : B ⟶ Canon.pathDiagram Y,
      r ≫ Canon.pathDiagram.eval Y 0 = q ≫ Canon.pathDiagram.eval Y 0 ∧
        r ≫ Canon.pathDiagram.eval Y 1 = q' ≫ Canon.pathDiagram.eval Y 0 ∧
          x ≫ r = (x ≫ q ≫ Canon.pathDiagram.eval Y 0) ≫ constPaths Y := by
  obtain ⟨e, rfl⟩ := edgePaths_surjective q
  obtain ⟨e', rfl⟩ := edgePaths_surjective q'
  have := Canon.mapSpace.fibration_precomp x hY
  have d := δ_eq_ofHom_edgePaths (B := B) (Y := Y)
  obtain ⟨r, r₁, r₀, hr⟩ := exists_edge_over_degenerate (Canon.mapSpace.precomp x Y) e e'
    (by rw [d e 1 0 (by decide), d e' 1 0 (by decide), h₁])
    (edgePaths_injective (by rw [← comp_edgePaths, ← comp_edgePaths, hx]))
  refine ⟨edgePaths r, edgePaths_eval r 0 1 (by decide) _ (r₁.trans (d e 0 1 (by decide))),
    edgePaths_eval r 1 0 (by decide) _ (r₀.trans (d e' 0 1 (by decide))), ?_⟩
  rw [comp_edgePaths, hr, d e 0 1 (by decide), Canon.mapSpace.precomp_ofHom]
  exact edgePaths_degenerate _

/-- The points of a diagram are monomorphisms. -/
theorem mono_point (x : 𝟙_ (J ⥤ SSet.{u}) ⟶ B) : Mono x :=
  (IsSplitMono.mk' ⟨toUnit B, toUnit_unique _ _⟩ : IsSplitMono x).mono

section Reading

variable {R U G : J ⥤ SSet.{0}} {B S H : J ⥤ SSet.{0}}

/-- **Readings constant at a point.** Let a composite through a weak equivalence be homotopic to
a map out of a second diagram, whose restriction to a part is homotopic to a given one. Then that
map factors, up to homotopy, through the middle diagram by a map which is constant on the units,
and the weak equivalence moves in its component so that both homotopies are constant at the
points. -/
theorem exists_pointed_reading (hS : Canon.IsInjectivelyFibrant S)
    (hH : Canon.IsInjectivelyFibrant H) (v : B ⟶ S) {ψ : S ⟶ H}
    (hψ : Canon.IsLevelwiseWeakEquivalence ψ) (c : B ⟶ G) (i : U ⟶ G) [Mono i]
    {x : 𝟙_ (J ⥤ SSet.{0}) ⟶ B} {z zR : 𝟙_ (J ⥤ SSet.{0}) ⟶ U}
    (hz : Canon.IsLevelwiseWeakEquivalence z) (hx : x ≫ c = z ≫ i) {ι : R ⟶ G}
    {r : 𝟙_ (J ⥤ SSet.{0}) ⟶ R} (hr : r ≫ ι = zR ≫ i) {κ : R ⟶ H} {g : G ⟶ H}
    (h : SameClass (v ≫ ψ) (c ≫ g)) (hκ : SameClass (ι ≫ g) κ) :
    ∃ (g' : G ⟶ S) (ψ' : S ⟶ H), SameClass ψ ψ' ∧ i ≫ g' = toUnit U ≫ x ≫ v ∧
      x ≫ v ≫ ψ' = r ≫ κ ∧
      (∃ q : B ⟶ Canon.pathDiagram S, q ≫ Canon.pathDiagram.eval S 0 = v ∧
        q ≫ Canon.pathDiagram.eval S 1 = c ≫ g' ∧ x ≫ q = (x ≫ v) ≫ constPaths S) ∧
      ∃ q : R ⟶ Canon.pathDiagram H, q ≫ Canon.pathDiagram.eval H 0 = ι ≫ g' ≫ ψ' ∧
        q ≫ Canon.pathDiagram.eval H 1 = κ ∧ r ≫ q = (r ≫ κ) ≫ constPaths H := by
  have := mono_point r
  have := mono_point x
  have := mono_point z
  have := mono_point (x ≫ v)
  obtain ⟨w, hw⟩ := (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hψ hS hH
    G).bijective_mapπ₀.2 (SSet.π₀.mk (Canon.mapSpace.ofHom g))
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective w
  obtain ⟨g₀, rfl⟩ := Canon.mapSpace.ofHom_surjective e
  rw [SSet.mapπ₀_mk, Canon.mapSpace.postcomp_ofHom] at hw
  have hw' : SameClass (g₀ ≫ ψ) g := hw
  obtain ⟨q₀, a₀, a₁⟩ := exists_paths_of_sameClass hS (sameClass_of_postcomp hS hH hψ
    (show SameClass (v ≫ ψ) ((c ≫ g₀) ≫ ψ) by
      rw [Category.assoc]
      exact h.trans (Canon.mapSpace.π₀_mk_ofHom_comp_left c hw').symm))
  obtain ⟨p, hp, hends⟩ := exists_paths_extension hS z hz (x ≫ q₀)
    ![toUnit U ≫ x ≫ v, i ≫ g₀] fun k ↦ by
      fin_cases k
      · refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) a₀).trans
          ((Category.id_comp _).symm.trans ?_))
        exact (congrArg (· ≫ x ≫ v) (toUnit_unique _ (z ≫ toUnit U))).trans (Category.assoc _ _ _)
      · refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) a₁).trans ?_)
        rw [reassoc_of% hx]
        rfl
  obtain ⟨s, hs, hs₁⟩ := exists_paths_lift hS i p g₀ 1 (hends 1)
  let g' := s ≫ Canon.pathDiagram.eval S 0
  have hg : SameClass g' g₀ :=
    (sameClass_of_paths hS s).trans (congrArg (fun f ↦ SSet.π₀.mk (Canon.mapSpace.ofHom f)) hs₁)
  have hi : i ≫ g' = toUnit U ≫ x ≫ v := by
    rw [← Category.assoc, hs]
    exact hends 0
  obtain ⟨q, b₀, b₁, b⟩ := exists_paths_relative hS x q₀ (c ≫ s)
    (by rw [a₁, Category.assoc, hs₁]) (by rw [reassoc_of% hx, hs, hp])
  rw [a₀] at b₀
  rw [Category.assoc] at b₁
  rw [a₀] at b
  have hg' : ∀ y : 𝟙_ (J ⥤ SSet.{0}) ⟶ U, y ≫ i ≫ g' = x ≫ v := fun y ↦ by
    rw [hi, ← Category.assoc y, toUnit_unique (y ≫ toUnit U) (𝟙 _), Category.id_comp]
  obtain ⟨t, t₀, t₁⟩ := exists_paths_of_sameClass hH (show SameClass κ (ι ≫ g' ≫ ψ) from
    hκ.symm.trans (Canon.mapSpace.π₀_mk_ofHom_comp_left ι
      (hw'.symm.trans (Canon.mapSpace.π₀_mk_ofHom_comp_right hg.symm ψ))))
  obtain ⟨s', hs', hs'₁⟩ := exists_paths_lift hH (x ≫ v) (r ≫ t) ψ 1
    (by rw [Category.assoc, t₁, reassoc_of% hr, reassoc_of% (hg' zR), Category.assoc])
  let ψ' := s' ≫ Canon.pathDiagram.eval H 0
  have hψ' : x ≫ v ≫ ψ' = r ≫ κ := by
    rw [← Category.assoc, ← Category.assoc, hs', Category.assoc, t₀]
  obtain ⟨q', c₀, c₁, c'⟩ := exists_paths_relative hH r (ι ≫ g' ≫ s') t
    (by rw [Category.assoc, Category.assoc, hs'₁, t₁])
    (by rw [reassoc_of% hr, reassoc_of% (hg' zR), ← Category.assoc, hs'])
  rw [Category.assoc, Category.assoc] at c₀
  rw [t₀] at c₁
  refine ⟨g', ψ', ?_, hi, hψ', ⟨q, b₀, b₁, b⟩, q', c₀, c₁, ?_⟩
  · exact ((sameClass_of_paths hH s').trans
      (congrArg (fun f ↦ SSet.π₀.mk (Canon.mapSpace.ofHom f)) hs'₁)).symm
  · rw [c']
    simp only [Category.assoc]
    rw [reassoc_of% hr, reassoc_of% (hg' zR)]
    simpa only [ψ', Category.assoc] using congrArg (· ≫ constPaths H) hψ'

end Reading

end FusionFieldTheory
