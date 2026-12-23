import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Restrictions that factor through a family of restrictions

Let `ι` and `L` be functors of shapes with transformations `θ₀, θ₁, …, θₙ` from `L` to `ι` such
that `θ₁, …, θₙ` split the target, and suppose that the source lifts along them so that `θ₀`
gives it back and each `θ j` a map through `a j`.  Then restriction along `ι` factors up to
homotopy through the precompositions with the `a j`.

## Main results

* `HigherCat.Bridge.powerDiagram`: a finite power of a diagram, with
  `HigherCat.Bridge.isIso_pi_lift_powerProj`.
* `HigherCat.Bridge.exists_factor_reindex`: the factorisation.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite

namespace HigherCat.Bridge

variable {D D' : Type} [SmallCategory D] [SmallCategory D']

/-- The power of a diagram, object by object. -/
noncomputable def powerDiagram (G : D ⥤ SSet.{u}) (n : ℕ) : D ⥤ SSet.{u} where
  obj d := ∏ᶜ fun _ : Fin n => G.obj d
  map f := Limits.Pi.map fun _ => G.map f
  map_id d := Limits.Pi.hom_ext _ _ fun j => by simp
  map_comp f g := Limits.Pi.hom_ext _ _ fun j => by simp

/-- A projection of a power. -/
noncomputable def powerProj (G : D ⥤ SSet.{u}) {n : ℕ} (j : Fin n) : powerDiagram G n ⟶ G where
  app d := Pi.π (fun _ : Fin n => G.obj d) j
  naturality d d' f := by simp [powerDiagram]

/-- The map into a power given by maps into the diagram. -/
noncomputable def powerLift {H G : D ⥤ SSet.{u}} {n : ℕ} (f : Fin n → (H ⟶ G)) :
    H ⟶ powerDiagram G n where
  app d := Pi.lift fun j => (f j).app d
  naturality d d' g := Limits.Pi.hom_ext _ _ fun j => by simp [powerDiagram]

/-- A component of the map into a power. -/
theorem powerLift_powerProj {H G : D ⥤ SSet.{u}} {n : ℕ} (f : Fin n → (H ⟶ G)) (j : Fin n) :
    powerLift f ≫ powerProj G j = f j :=
  NatTrans.ext (funext fun _ => limit.lift_π _ _)

/-- Coherent transformations into a power are the families of coherent transformations. -/
theorem isIso_pi_lift_powerProj (F G : D ⥤ SSet.{u}) (n : ℕ) :
    IsIso (Pi.lift fun j : Fin n => coherentNat.postcomp F (powerProj G j)) := by
  let u := Pi.lift fun j : Fin n => coherentNat.postcomp F (powerProj G j)
  have hu : ∀ j, u ≫ Pi.π _ j = coherentNat.postcomp F (powerProj G j) := fun j =>
    limit.lift_π _ _
  have happ : ∀ (l : SimplexCategoryᵒᵖ) (φ : (coherentNat F (powerDiagram G n)).obj l) (j),
      (Pi.π (fun _ : Fin n => coherentNat F G) j).app l (u.app l φ) =
        (coherentNat.postcomp F (powerProj G j)).app l φ := fun l φ j =>
    congrArg (fun f => f φ) (congrArg ConcreteCategory.hom (congrArg (fun f => f.app l) (hu j)))
  have : ∀ l, IsIso (u.app l) := fun l => by
    refine (isIso_iff_bijective _).2 ⟨fun φ ψ h => ?_, fun y => ?_⟩
    · refine Subtype.ext (funext fun m => funext fun σ => Limits.Pi.hom_ext _ _ fun j => ?_)
      have e := ((happ l φ j).symm.trans (congrArg _ h)).trans (happ l ψ j)
      exact congrFun (congrFun (congrArg Subtype.val e) m) σ
    · let φ := fun j => (Pi.π (fun _ : Fin n => coherentNat F G) j).app l y
      have hφ : CoherentFamily.IsCoherent
          (G := powerDiagram G n) fun m σ => Pi.lift fun j => (φ j).1 m σ := fun a m θ σ => by
        refine Limits.Pi.hom_ext _ _ fun j => ?_
        have := (φ j).2 a m θ σ
        dsimp only [powerDiagram]
        erw [Category.assoc, Category.assoc, Limits.Pi.map_π, limit.lift_π_assoc, Category.assoc,
          limit.lift_π]
        exact this
      refine ⟨⟨_, hφ⟩, ?_⟩
      refine SSet.yonedaEquiv.symm.injective (Limits.Pi.hom_ext _ _ fun j => ?_)
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      refine (happ l _ j).trans (Subtype.ext (funext fun m => funext fun σ => ?_))
      exact limit.lift_π _ _
  exact NatIso.isIso_of_isIso_app u

variable (ι L : D ⥤ D') {F F₁ G : D' ⥤ SSet.{u}} {n : ℕ}

/-- Restriction along `ι` factors up to homotopy through the precompositions with the `a j`. -/
theorem exists_factor_reindex (hG : ∀ d, SSet.KanComplex (G.obj d)) (θ₀ : L ⟶ ι)
    (θ : Fin n → (L ⟶ ι)) (Λ : ι ⋙ F ⟶ L ⋙ F) (a : Fin n → (F₁ ⟶ F))
    (b : Fin n → (ι ⋙ F ⟶ ι ⋙ F₁)) (h₀ : Λ ≫ Functor.whiskerRight θ₀ F = 𝟙 _)
    (h : ∀ j, Λ ≫ Functor.whiskerRight (θ j) F = b j ≫ Functor.whiskerLeft ι (a j))
    (hσ : ∀ d, IsWeakEquivalence (Pi.lift fun j => G.map ((θ j).app d))) :
    ∃ e : (∏ᶜ fun _ : Fin n => coherentNat F₁ G) ⟶ coherentNat (ι ⋙ F) (ι ⋙ G),
      HomotopyClass.mk (coherentNat.reindex ι F G) =
        HomotopyClass.mk ((Pi.lift fun j => coherentNat.precomp (a j) G) ≫ e) := by
  let ψ : coherentNat F G ⟶ coherentNat (ι ⋙ F) (L ⋙ G) :=
    coherentNat.reindex L F G ≫ coherentNat.precomp Λ (L ⋙ G)
  have hψ : ∀ φ : L ⟶ ι, HomotopyClass.mk (ψ ≫ coherentNat.postcomp _ (Functor.whiskerRight φ G)) =
      HomotopyClass.mk (coherentNat.reindex ι F G ≫
        coherentNat.precomp (Λ ≫ Functor.whiskerRight φ F) _) := fun φ => by
    have e := HomotopyClass.mk_comp_congr_left (homotopyClass_reindex φ F G)
      (coherentNat.precomp Λ (ι ⋙ G))
    refine Eq.trans (congrArg HomotopyClass.mk ?_) (e.trans (congrArg HomotopyClass.mk ?_))
    · rw [Category.assoc, Category.assoc, coherentNat.precomp_postcomp]
    · rw [Category.assoc, coherentNat.precomp_comp]
  let σ : coherentNat (ι ⋙ F) (L ⋙ G) ⟶ ∏ᶜ fun _ : Fin n => coherentNat (ι ⋙ F) (ι ⋙ G) :=
    Pi.lift fun j => coherentNat.postcomp _ (Functor.whiskerRight (θ j) G)
  have hH : ∀ d, SSet.KanComplex ((powerDiagram (ι ⋙ G) n).obj d) := fun d =>
    @kanComplex_pi _ (fun _ : Fin n => (ι ⋙ G).obj d) fun _ => hG _
  have hσ' : IsWeakEquivalence σ := by
    have := isIso_pi_lift_powerProj (ι ⋙ F) (ι ⋙ G) n
    have e : σ = coherentNat.postcomp _ (powerLift fun j => Functor.whiskerRight (θ j) G) ≫
        Pi.lift fun j => coherentNat.postcomp (ι ⋙ F) (powerProj (ι ⋙ G) j) := by
      refine Limits.Pi.hom_ext _ _ fun j => ?_
      rw [Category.assoc, limit.lift_π, limit.lift_π, Fan.mk_π_app, Fan.mk_π_app,
        ← coherentNat.postcomp_comp, powerLift_powerProj]
    rw [e]
    exact (isWeakEquivalence_postcomp (G := L ⋙ G) _
      (β := powerLift fun j => Functor.whiskerRight (θ j) G) hσ (fun d => hG _) hH).comp
      (isWeakEquivalence_of_isIso _)
  have hM : SSet.KanComplex (coherentNat (ι ⋙ F) (L ⋙ G)) :=
    kanComplex_coherentNat _ fun d => hG _
  have hN : ∀ _ : Fin n, SSet.KanComplex (coherentNat (ι ⋙ F) (ι ⋙ G)) := fun _ =>
    kanComplex_coherentNat _ fun d => hG _
  have hP : SSet.KanComplex (∏ᶜ fun _ : Fin n => coherentNat (ι ⋙ F) (ι ⋙ G)) :=
    @kanComplex_pi _ (fun _ : Fin n => coherentNat (ι ⋙ F) (ι ⋙ G)) hN
  obtain ⟨τ, hτ, -⟩ := hσ'.exists_homotopyInverse
  let q : Fin n → (coherentNat F₁ G ⟶ coherentNat (ι ⋙ F) (ι ⋙ G)) := fun j =>
    coherentNat.reindex ι F₁ G ≫ coherentNat.precomp (b j) _
  refine ⟨Limits.Pi.map q ≫ τ ≫ coherentNat.postcomp _ (Functor.whiskerRight θ₀ G), ?_⟩
  have hq : ∀ j, HomotopyClass.mk (ψ ≫ coherentNat.postcomp _ (Functor.whiskerRight (θ j) G)) =
      HomotopyClass.mk (coherentNat.precomp (a j) G ≫ q j) := fun j => by
    refine (hψ (θ j)).trans (congrArg HomotopyClass.mk ?_)
    rw [h, coherentNat.precomp_comp]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (coherentNat.precomp_reindex ι (a j) G).symm)).trans (Category.assoc _ _ _)
  have hdiag : ∀ {Z : SSet.{u}} (f : ∀ _ : Fin n, coherentNat F G ⟶ Z),
      Pi.lift f = Pi.lift (fun _ : Fin n => 𝟙 (coherentNat F G)) ≫ Limits.Pi.map f := fun f =>
    Limits.Pi.hom_ext _ _ fun j => by simp
  have hprod : HomotopyClass.mk (ψ ≫ σ) = HomotopyClass.mk
      ((Pi.lift fun j => coherentNat.precomp (a j) G) ≫ Limits.Pi.map q) := by
    have e₁ : ψ ≫ σ = Pi.lift fun j =>
        ψ ≫ coherentNat.postcomp _ (Functor.whiskerRight (θ j) G) :=
      Limits.Pi.hom_ext _ _ fun j => by simp [σ]
    have e₂ : (Pi.lift fun j => coherentNat.precomp (a j) G) ≫ Limits.Pi.map q =
        Pi.lift fun j => coherentNat.precomp (a j) G ≫ q j :=
      Limits.Pi.hom_ext _ _ fun j => by simp
    rw [e₁, e₂, hdiag, hdiag (fun j => coherentNat.precomp (a j) G ≫ q j)]
    exact HomotopyClass.mk_comp_congr_right _ (HomotopyClass.mk_pi_map_congr hq)
  refine Eq.trans ?_ ((HomotopyClass.mk_comp_congr_left hprod
    (τ ≫ coherentNat.postcomp _ (Functor.whiskerRight θ₀ G))).trans
      (congrArg HomotopyClass.mk (Category.assoc _ _ _)))
  refine Eq.trans ?_ (congrArg HomotopyClass.mk (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (HomotopyClass.mk_comp_congr_right ψ
    (((HomotopyClass.mk_comp_congr_left hτ _).trans (congrArg _ (Category.id_comp _))).symm.trans
      (congrArg HomotopyClass.mk (Category.assoc _ _ _))))
  refine ((hψ θ₀).trans ?_).symm
  rw [h₀, coherentNat.precomp_id, Category.comp_id]

end HigherCat.Bridge
