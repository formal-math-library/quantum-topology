/-
The values at morphisms of families of half planes as morphisms of families of categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ValComparison
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesPseudo
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingCocone

/-!
# Values as morphisms of powers

In each target, the value of a cocone at a morphism of families of half planes is cocontinuous and
linear in each source sent there, so it is a morphism between powers of the category; the values at
classes of paths and the comparisons at composites are isomorphisms of such morphisms.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.valHom σ f`: the value as a morphism of powers.
* `HalfPlane.valFunctor σ m n`: its dependence on classes of paths.
* `HalfPlane.ValComparison.cell`, `HalfPlane.unitCell`: the comparisons as isomorphisms.

## Main results

* `HalfPlane.isCocontinuousMultilinear_value`: multilinearity of the values at a family of discs.
* `ValComparison.cell_left`, `cell_right`, `cell_assoc`, `unit_cell`, `cell_unit`: their laws.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

open PrTensor PrTensor.PrOp.Fam

universe w

/-- A law at a cast composite gives the law at the cast of it. -/
theorem cast_comp_comp_eq_id {C : Type*} [Category C] {a b c : C} (e : a = b) (f : b ⟶ c)
    (g : c ⟶ a) {h : b = a} (key : f ≫ g ≫ 𝟙 a = eqToHom h) :
    (eqToHom e ≫ f) ≫ g = 𝟙 a := by
  subst e
  simpa using key

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  (σ : DiscCocone k A.carrier A.carrier orientation)

/-- The values at a family of discs are cocontinuous and linear in each object. -/
theorem isCocontinuousMultilinear_value {K : Type} [TopologicalSpace K] [DiscreteTopology K]
    [Finite K] [DecidableEq K] (e : Emb K) :
    IsCocontinuousMultilinear k (C := fun _ : K => A.carrier) ((value σ K).obj ⟨e⟩) := by
  intro i x
  obtain ⟨j, rfl⟩ := (numbering K).surjective i
  let Φ := (σ.value (Nat.card K)).obj ⟨numbered (numbering K) e⟩
  let X : Fin (Nat.card K) → A.carrier := fun j' => x (numbering K j')
  let u : DiscTuple.update X j ⋙ Φ ≅ single (C := fun _ : K => A.carrier) x (numbering K j) ⋙
      (value σ K).obj ⟨e⟩ :=
    Functor.isoWhiskerRight (updateSingleIso X j ≪≫ eqToIso
      (single_comp_comap (C := fun _ : K => A.carrier) x (numbering K).injective j).symm) Φ ≪≫
      Functor.associator _ _ _
  have := σ.additive (numbered (numbering K) e) X j
  have := σ.linear (numbered (numbering K) e) X j
  have := σ.preservesColimits (numbered (numbering K) e) X j
  exact ⟨Functor.additive_of_iso u, Functor.linear_of_iso k u,
    Limits.preservesColimits_of_natIso u⟩

variable {l m n p : ℕ}

/-- The value at a morphism of families of half planes as a morphism of powers. -/
def valHom (f : Mor m n) : planesPower A m ⟶ planesPower A n :=
  PrOp.Fam.Hom.mk' (X := planesPower A m) (Y := planesPower A n) f.index
    (fun j => (value σ (Fibre f.index j)).obj ⟨f.2 j⟩)
    fun _ => isCocontinuousMultilinear_value σ _

variable (m n) in
/-- The values at morphisms and classes of paths, as morphisms of powers. -/
def valFunctor : FundamentalGroupoid (Mor m n) ⥤ (planesPower A m ⟶ planesPower A n) where
  obj f := valHom σ f.as
  map γ := PrOp.Fam.Hom.homMk
    (congrArg (fun q (o : Option (Fin m)) => o.bind q) (index_eq_of_hom γ).symm)
    ((Val σ m n).mapIso (asIso γ))
  map_id f := hom₂_ext ((Val σ m n).map_id f)
  map_comp γ δ := hom₂_ext ((Val σ m n).map_comp γ δ)

variable {σ} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- The comparison at a composite as an isomorphism of morphisms of powers. -/
def cell (f : Mor l m) (g : Mor m n) (h : Mor l n) (e : f.comp g = h) :
    valHom σ h ⟶ valHom σ f ≫ valHom σ g :=
  PrOp.Fam.Hom.homMk
    (funext fun o => by subst e; exact (Option.bind_assoc o f.index g.index).symm)
    (eqToIso (congrArg (fun a => (Val σ l n).obj ⟨a⟩) e.symm) ≪≫ V.comp f g)

/-- The comparison at a composite itself. -/
theorem cellApp_cell (f : Mor l m) (g : Mor m n) (x : (planesPower A l).total) :
    cellApp (V.cell f g (f.comp g) rfl) x = (V.comp f g).hom.app x :=
  congrArg (fun a => a.app x) (Category.id_comp (V.comp f g).hom)

/-- The comparison at a composite, from that at the composite itself. -/
theorem cellApp_cell_eq (f : Mor l m) (g : Mor m n) {h : Mor l n} (e : f.comp g = h)
    (x : (planesPower A l).total) :
    cellApp (V.cell f g h e) x =
      eqToHom (congrArg (fun a => ((Val σ l n).obj ⟨a⟩).obj x) e.symm) ≫
        (V.comp f g).hom.app x := by
  subst e
  rw [cellApp_cell, eqToHom_refl, Category.id_comp]

/-- The comparisons are natural in paths of the first morphisms. -/
theorem cell_left {f f' : Mor l m} (γ : Path f f') (g : Mor m n) {h h' : Mor l n}
    (e : f.comp g = h) (e' : f'.comp g = h') (P : Path h h') (hP : ∀ t, P t = (γ t).comp g)
    (x : (planesPower A l).total) :
    ((Val σ l n).map (X := ⟨h⟩) (Y := ⟨h'⟩) (Path.Homotopic.Quotient.mk P)).app x ≫
        cellApp (V.cell f' g h' e') x =
      cellApp (V.cell f g h e) x ≫ ((Val σ m n).obj ⟨g⟩).map
        (((Val σ l m).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ)).app x) := by
  subst e e'
  obtain rfl : P = γ.map (Mor.postMap g).continuous := Path.ext (funext hP)
  rw [cellApp_cell, cellApp_cell]
  exact congrArg (fun a => a.app x) (V.comp_left γ g)

/-- The comparisons are natural in paths of the second morphisms. -/
theorem cell_right (f : Mor l m) {g g' : Mor m n} (γ : Path g g') {h h' : Mor l n}
    (e : f.comp g = h) (e' : f.comp g' = h') (P : Path h h') (hP : ∀ t, P t = f.comp (γ t))
    (x : (planesPower A l).total) :
    ((Val σ l n).map (X := ⟨h⟩) (Y := ⟨h'⟩) (Path.Homotopic.Quotient.mk P)).app x ≫
        cellApp (V.cell f g' h' e') x =
      cellApp (V.cell f g h e) x ≫ ((Val σ m n).map (X := ⟨g⟩) (Y := ⟨g'⟩)
        (Path.Homotopic.Quotient.mk γ)).app (((Val σ l m).obj ⟨f⟩).obj x) := by
  subst e e'
  obtain rfl : P = γ.map (Mor.preMap f).continuous := Path.ext (funext hP)
  rw [cellApp_cell, cellApp_cell]
  exact congrArg (fun a => a.app x) (V.comp_right f γ)

/-- The comparisons are associative. -/
theorem cell_assoc (f : Mor l m) (g : Mor m n) (h : Mor n p) (fg : Mor l n) (gh : Mor m p)
    (d : Mor l p) (h₁ : f.comp g = fg) (h₂ : g.comp h = gh) (h₃ : fg.comp h = d)
    (h₄ : f.comp gh = d) (x : (planesPower A l).total) :
    cellApp (V.cell fg h d h₃) x ≫
        ((Val σ n p).obj ⟨h⟩).map (cellApp (V.cell f g fg h₁) x) =
      cellApp (V.cell f gh d h₄) x ≫
        cellApp (V.cell g h gh h₂) (((Val σ l m).obj ⟨f⟩).obj x) := by
  subst h₁ h₂ h₃
  have key := congrArg (fun a => a.app x) (V.assoc f g h)
  simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id] at key
  rw [cellApp_cell, cellApp_cell, cellApp_cell, cellApp_cell_eq]
  exact key.trans (Category.assoc _ _ _).symm

end ValComparison

variable (σ ψ) in
/-- The comparison at an identity as an isomorphism of morphisms of powers. -/
def unitCell (a : Mor m m) (ha : a = Mor.id m) : valHom σ a ⟶ 𝟙 (planesPower A m) :=
  PrOp.Fam.Hom.homMk (funext fun o => by subst ha; exact Option.bind_fun_some o)
    (eqToIso (congrArg (fun a => (Val σ m m).obj ⟨a⟩) ha) ≪≫ idAt σ ψ m)

/-- The comparison at the identity itself. -/
theorem cellApp_unitCell (x : (planesPower A m).total) :
    cellApp (unitCell σ ψ (Mor.id m) rfl) x = (idAt σ ψ m).hom.app x :=
  congrArg (fun a => a.app x) (Category.id_comp (idAt σ ψ m).hom)

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- The comparisons are unital on the left. -/
theorem unit_cell (a : Mor m m) (ha : a = Mor.id m) (g : Mor m n) (e : a.comp g = g)
    (x : (planesPower A m).total) :
    cellApp (V.cell a g g e) x ≫ ((Val σ m n).obj ⟨g⟩).map (cellApp (unitCell σ ψ a ha) x) =
      𝟙 _ := by
  subst ha
  have key := congrArg (fun a => a.app x) (V.id_comp g)
  simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app] at key
  rw [cellApp_unitCell, cellApp_cell_eq]
  exact cast_comp_comp_eq_id _ _ _ key

/-- The comparisons are unital on the right. -/
theorem cell_unit (f : Mor m n) (a : Mor n n) (ha : a = Mor.id n) (e : f.comp a = f)
    (x : (planesPower A m).total) :
    cellApp (V.cell f a f e) x ≫ cellApp (unitCell σ ψ a ha) (((Val σ m n).obj ⟨f⟩).obj x) =
      𝟙 _ := by
  subst ha
  have key := congrArg (fun a => a.app x) (V.comp_id f)
  simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app] at key
  rw [cellApp_unitCell, cellApp_cell_eq]
  exact cast_comp_comp_eq_id _ _ _ key

end ValComparison

end FactorizationHomology.Bridge.HalfPlane

end
