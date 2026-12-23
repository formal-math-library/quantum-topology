/-
The states of the surface of a decorated sphere that all shells fix.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PositionExists
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PositionUnique
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellValues
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.StandardStates

/-!
# The invariant states on the surface of a decorated sphere

A Reshetikhin–Turaev theory assigns a state space to the surface of a decorated sphere, which is
triangulated by the sphere and has the punctures as marked points.  A shell acts on it by a bordism
with a ribbon graph.  The vectors that all shells fix are the states of the invariant labels: a
label is a coupon in the ball, from which ribbons lead to the punctures.

## Main definitions

* `DefectTQFT.RTDefect.IsSurfaceRibbonisation h τ e H V`: the shell `H` as a bordism `V` with a
  ribbon graph on the surface.
* `DefectTQFT.RTDefect.labelBall M x F`: the ball with the label `x` as a coupon.

## Main results

* `DefectTQFT.RTDefect.exists_isSurfaceRibbonisation`: every shell is such a bordism.
* `DefectTQFT.RTDefect.forall_map_eq_iff_fillingVector`: the vectors that all shells fix.
-/

open BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR Supplements
  MonoidalCategory RibbonGraphB TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} {τ : d.sphere.Space ≃ₜ d.surface.surface.carrier}

section Values

variable [IsAlgClosed k] [LeftRigidCategory (regionProduct E d.regions).carrier] {D : k}
  (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model)
  {S : FurtherTheory.PointSphere (FurtherTheory.RTDefect.higherData P E)}

/-- The bordism `V` on the surface of the decorated sphere `d` is a **ribbonisation** of the shell
`H`.  It is one on the sphere with a row of punctures between two cylinders.  These give the
punctures their signs and lead to the surface. -/
def IsSurfaceRibbonisation (h : IsEquator d left right back)
    (τ : d.sphere.Space ≃ₜ d.surface.surface.carrier) (e : S.1.complex.Iso d.sphere)
    (H : S.1 ⟶ S.1) (V : DecoratedCobordism d.surface d.surface) : Prop :=
  ∃ (F : SurfaceIso d.surface (punctureSphere d)) (hθ : IsRibbon (regionProduct E d.regions).twist)
    (W : DecoratedCobordism (strandSphere d) (strandSphere d)) (X : DecoratedCobordism _ _),
    IsStandardPosition h τ F ∧ IsRibbonisation h e H W ∧
      ((positiveCylinder d hθ).relabelIn F).IsGluing W X ∧
        X.IsGluing ((negativeCylinder d hθ).relabelOut F.symm) V

/-- The ball on the surface of the decorated sphere `d` with the label `x` as a coupon, from which
ribbons lead to the punctures. -/
def labelBall (x : PointLabel h) (F : SurfaceIso d.surface (punctureSphere d)) :
    DecoratedCobordism DecoratedSurface.empty d.surface :=
  (drawnBall M (drawing
    (bentCoupon StrandLabel.obj (d.strand false) (d.strand true) x.hom))).relabelOut F.symm

/-- **Every shell has a ribbonisation on the surface.** -/
theorem exists_isSurfaceRibbonisation (hτ : IsMarkedBy d τ)
    (hθ : IsRibbon (regionProduct E d.regions).twist)
    (like : HasLikeWalls d.around d.sphere d.strand) (e : S.1.complex.Iso d.sphere) {H : S.1 ⟶ S.1}
    (hH : FurtherTheory.IsShell S H) : ∃ V, IsSurfaceRibbonisation h τ e H V := by
  obtain ⟨F, hF⟩ := exists_isStandardPosition h hτ
  obtain ⟨W, hW⟩ := exists_isRibbonisation h like e hH
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing ((positiveCylinder d hθ).relabelIn F) W
  obtain ⟨V, hV⟩ := DecoratedCobordism.exists_isGluing X
    ((negativeCylinder d hθ).relabelOut F.symm)
  exact ⟨V, F, hθ, W, X, hF, hW, hX, hV⟩

/-- The states of the surface are those of the row of punctures. -/
def surfaceIso (hθ : IsRibbon (regionProduct E d.regions).twist)
    (F : SurfaceIso d.surface (punctureSphere d)) : Z.obj d.surface ≅ Z.obj (strandSphere d) :=
  DefectTQFT.MappingCylinder.operator Z.isGraphTQFT.1 F ≪≫
    ⟨Z.map (positiveCylinder d hθ), Z.map (negativeCylinder d hθ), map_positiveCylinder_comp Z M hθ,
      map_negativeCylinder_comp Z M hθ⟩

/-- This is how a ribbonisation acts. -/
theorem map_eq_of_isGluing (hθ : IsRibbon (regionProduct E d.regions).twist)
    {F : SurfaceIso d.surface (punctureSphere d)}
    {W : DecoratedCobordism (strandSphere d) (strandSphere d)} {X : DecoratedCobordism _ _}
    {V : DecoratedCobordism d.surface d.surface}
    (hX : ((positiveCylinder d hθ).relabelIn F).IsGluing W X)
    (hV : X.IsGluing ((negativeCylinder d hθ).relabelOut F.symm) V) :
    Z.map V = (surfaceIso Z M hθ F).hom ≫ Z.map W ≫ (surfaceIso Z M hθ F).inv := by
  have h := Z.isGraphTQFT.1
  refine (h.map_comp _ _ _ hV).trans ((congrArg₂ (fun f g => f ≫ g) ((h.map_comp _ _ _ hX).trans
    (congrArg (· ≫ Z.map W) (DefectTQFT.MappingCylinder.map_relabelIn h _ F)))
    (DefectTQFT.MappingCylinder.map_relabelOut h _ F.symm)).trans ?_)
  exact Category.assoc _ _ _

/-- The state of a label on the surface and on the row of punctures. -/
theorem surfaceIso_labelBall (hθ : IsRibbon (regionProduct E d.regions).twist) (x : PointLabel h)
    (F : SurfaceIso d.surface (punctureSphere d)) :
    (surfaceIso Z M hθ F).hom.hom (fillingVector Z.map Z.unit (labelBall M x F)) =
      strandState Z M x.hom := by
  refine Eq.trans ?_ (map_positiveCylinder Z M hθ x.hom (figure_drawing
    (bentCoupon StrandLabel.obj (d.strand false) (d.strand true) x.hom)))
  refine congrArg (Z.map (positiveCylinder d hθ)).hom ?_
  have h := DefectTQFT.MappingCylinder.map_relabelOut Z.isGraphTQFT.1 (drawnBall M (drawing
    (bentCoupon StrandLabel.obj (d.strand false) (d.strand true) x.hom))) F.symm
  refine (congrArg (fun f => (DefectTQFT.MappingCylinder.operator Z.isGraphTQFT.1 F).hom.hom
    ((Z.unit.hom ≫ f).hom (1 : k))) h).trans ?_
  exact ConcreteCategory.congr_hom
    (DefectTQFT.MappingCylinder.operator Z.isGraphTQFT.1 F).inv_hom_id _

/-- **The vectors that all shells fix are the states of the invariant labels.** -/
theorem forall_map_eq_iff_fillingVector (hτ : IsMarkedBy d τ)
    (like : HasLikeWalls d.around d.sphere d.strand) (e : S.1.complex.Iso d.sphere)
    {ψ : Z.obj d.surface} :
    (∀ H, FurtherTheory.IsShell S H → ∀ V, IsSurfaceRibbonisation h τ e H V →
      (Z.map V).hom ψ = ψ) ↔ ∃ x : PointLabel h, x.IsInvariant like ∧
        ∃ F, IsStandardPosition h τ F ∧ fillingVector Z.map Z.unit (labelBall M x F) = ψ := by
  have inv_hom {A B : ModuleCat.{v} k} (f : A ≅ B) (y : B) : f.hom.hom (f.inv.hom y) = y :=
    ConcreteCategory.congr_hom f.inv_hom_id y
  have hom_inv {A B : ModuleCat.{v} k} (f : A ≅ B) (y : A) : f.inv.hom (f.hom.hom y) = y :=
    ConcreteCategory.congr_hom f.hom_inv_id y
  constructor
  · intro H
    have hθ := Z.isModular.1.2
    obtain ⟨F, hF⟩ := exists_isStandardPosition h hτ
    let f := surfaceIso Z M hθ F
    obtain ⟨x, hx, hxψ⟩ := (forall_map_eq_iff Z M like e (ψ := f.hom.hom ψ)).1 fun K hK W hW => by
      obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing ((positiveCylinder d hθ).relabelIn F) W
      obtain ⟨V, hV⟩ := DecoratedCobordism.exists_isGluing X
        ((negativeCylinder d hθ).relabelOut F.symm)
      have h₁ := H K hK V ⟨F, hθ, W, X, hF, hW, hX, hV⟩
      rw [map_eq_of_isGluing Z M hθ hX hV] at h₁
      exact (inv_hom f _).symm.trans (congrArg f.hom.hom h₁)
    refine ⟨x, hx, F, hF, ?_⟩
    exact (hom_inv f _).symm.trans ((congrArg f.inv.hom
      ((surfaceIso_labelBall Z M hθ x F).trans hxψ)).trans (hom_inv f ψ))
  · rintro ⟨x, hx, F, hF, rfl⟩ K hK V ⟨F', hθ, W, X, hF', hW, hX, hV⟩
    have e₁ : surfaceIso Z M hθ F' = surfaceIso Z M hθ F := by
      rw [surfaceIso, surfaceIso, hF'.operator_eq Z hτ hF]
    have h₁ := (forall_map_eq_iff Z M like e).2 ⟨x, hx, rfl⟩ K hK W hW
    rw [map_eq_of_isGluing Z M hθ hX hV, e₁]
    have h₂ := surfaceIso_labelBall Z M hθ x F
    refine (congrArg (fun y => (surfaceIso Z M hθ F).inv.hom ((Z.map W).hom y)) h₂).trans
      ((congrArg (surfaceIso Z M hθ F).inv.hom (h₁.trans h₂.symm)).trans (hom_inv _ _))

end Values

end DefectTQFT.RTDefect

end
