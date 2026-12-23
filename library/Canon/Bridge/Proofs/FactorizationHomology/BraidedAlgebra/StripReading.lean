/-
The cells of strips on coordinates from their readings in variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripCells
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProduct
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ProjectionIsos
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanePaths

/-!
# Cells of strips from variables

Let one plane have a variable inverse to its coordinate, and let families of two and three planes
have variables that are read by the projections. Readings of the multiplication and the unit by
strips, their whiskerings and the exchange in the variables become isomorphisms on coordinates,
and the equations of the standard isotopies in the variables become equations on coordinates.

The readings are given by generators in variables and the twist by the loop of rotations.

## Main definitions

* `PlaneCoordinates.reading`: a morphism into one coordinate, in the variable.
* `PlaneCoordinates.descend`: an isomorphism on coordinates from one in the variable.
* `PlaneCoordinates.coordIso`: a coordinate of a morphism to two planes, from its variable.

## Main results

* `PlaneCoordinates.move_eq_comp_lift`: an equation of moved morphisms from their readings.
* `PlaneCoordinates.exists_stripCells`: the cells of strips from the readings.
-/

universe v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P}

/-- The functor of a morphism equal to the identity of one plane. -/
def appIdIso {hP : ∀ n, P (planes.{w} n)} {n : ℕ} {e : planes.{w} n ⟶ planes.{w} n}
    (he : e = 𝟙 _) : planesMap F hP e ≅ 𝟭 (F.obj (planesObj hP n)) :=
  eqToIso (congrArg (planesMap F hP) he) ≪≫ F.mapId (planesObj hP n)

/-- A path carried back after the path acts as the identity. -/
theorem map_symm_comp_map {D D' : {D : OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false) // P D}} {f g : D.1 ⟶ D'.1} (p : Path f g)
    (z : F.obj D) : ((F.map D D').map (pathClass p.symm)).app z ≫
      ((F.map D D').map (pathClass p)).app z = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, pathClass_symm, Groupoid.inv_comp,
    CategoryTheory.Functor.map_id]
  rfl

section Squares

variable {C : Type u} [Category.{v} C]

theorem three_squares {a a' b b' c c' d d' : C} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {k : d ⟶ d'} {i : a ⟶ b} {i' : a' ⟶ b'} {j : b ⟶ c} {j' : b' ⟶ c'} {e : c ⟶ d} {e' : c' ⟶ d'}
    (h₁ : f ≫ i' = i ≫ g) (h₂ : g ≫ j' = j ≫ h) (h₃ : h ≫ e' = e ≫ k) :
    f ≫ i' ≫ j' ≫ e' = (i ≫ j ≫ e) ≫ k := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

theorem square_comparison {D : Type u} [Category.{v} D] (u : D ⥤ C) {a a' e : C} {b₀ b b' d : D}
    {f : a ⟶ a'} {g : b ⟶ b'} {i : a ⟶ u.obj b} {i' : a' ⟶ u.obj b'} (h : f ≫ i' = i ≫ u.map g)
    (c : b₀ ≅ b) (q : b' ⟶ d) (r : u.obj d ⟶ e) :
    f ≫ i' ≫ u.map q ≫ r = i ≫ u.map c.inv ≫ u.map (c.hom ≫ g ≫ q) ≫ r := by
  rw [← u.map_comp_assoc c.inv, c.inv_hom_id_assoc, u.map_comp_assoc, reassoc_of% h]

theorem square_composite {D : Type u} [Category.{v} D] (u : D ⥤ C) {a a' e : C} {b₀ b b' d : D}
    (c : b₀ ⟶ b) {g : b ⟶ b'} {q : b' ⟶ d} {r : u.obj d ⟶ e} {i : u.obj b ⟶ a}
    {i' : u.obj b' ⟶ a'} {f : a ⟶ a'} {t : a' ⟶ e} {s : a ⟶ e} (h : u.map g ≫ i' = i ≫ f)
    (hq : u.map q ≫ r = i' ≫ t) (hs : f ≫ t = s) :
    u.map (c ≫ g ≫ q) ≫ r = u.map c ≫ i ≫ s := by
  rw [u.map_comp, u.map_comp, Category.assoc, Category.assoc, hq, reassoc_of% h, hs]

section Equations

variable [MonoidalCategory C] {D : Type u} [Category.{v} D] (u : D ⥤ C)

/-- The associator between two products in variables, and then in given values. -/
theorem strip_assoc_equation {bL bR dL dR : D} {eq : bL ⟶ bR} {cL : bL ⟶ dL} {cR : bR ⟶ dR}
    {cA : dL ⟶ dR} {L₀ L₁ R₀ R₁ a b c a' b' c' : C} {μL : u.obj dL ⟶ L₀ ⊗ L₁}
    {μR : u.obj dR ⟶ R₀ ⊗ R₁} {l₀ : L₀ ⟶ a ⊗ b} {l₁ : L₁ ⟶ c} {r₀ : R₀ ⟶ a}
    {r₁ : R₁ ⟶ b ⊗ c} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {f₀ : a ⊗ b ⟶ a' ⊗ b'}
    {f₁ : c ⟶ c'} {g₀ : a ⟶ a'} {g₁ : b ⊗ c ⟶ b' ⊗ c'} (hq : cL ≫ cA = eq ≫ cR)
    (hG : μL ≫ (l₀ ⊗ₘ l₁) ≫ (α_ a b c).hom = u.map cA ≫ μR ≫ (r₀ ⊗ₘ r₁))
    (hf₀ : f₀ = (f ⊗ₘ g)) (hf₁ : f₁ = h) (hg₀ : g₀ = f) (hg₁ : g₁ = (g ⊗ₘ h)) :
    u.map eq ≫ u.map cR ≫ μR ≫ ((r₀ ≫ g₀) ⊗ₘ (r₁ ≫ g₁)) =
      (u.map cL ≫ μL ≫ ((l₀ ≫ f₀) ⊗ₘ (l₁ ≫ f₁))) ≫ (α_ a' b' c').hom := by
  subst hf₀ hf₁ hg₀ hg₁
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ← u.map_comp_assoc, ← hq,
    u.map_comp_assoc, ← reassoc_of% hG]
  simp only [Category.assoc, associator_naturality]

omit [MonoidalCategory C] in
/-- The inverse of a unitor from its cell. -/
theorem unit_raw {e b d z : D} {q : e ⟶ b} {c : b ⟶ d} {cU : d ⟶ z} {i : e ⟶ z} {S T : C}
    {μ : u.obj d ⟶ S} {s : S ⟶ T} {lam : T ⟶ u.obj z} {linv : u.obj z ⟶ T}
    (hq : q ≫ c ≫ cU = i) (hG : μ ≫ s ≫ lam = u.map cU) (hl : linv ≫ lam = 𝟙 _) [IsIso lam] :
    u.map q ≫ u.map c ≫ μ ≫ s = u.map i ≫ linv := by
  rw [← cancel_mono lam]
  simp only [Category.assoc, hl, hG, Category.comp_id, ← u.map_comp, hq]

/-- A unit before a value, carried to a given value. -/
theorem left_unit_equation {S P₀ P₁ T T' U : C} (c : S ⟶ U) (μ : U ⟶ P₀ ⊗ P₁)
    (a₀ : P₀ ⟶ 𝟙_ C) (a₁ : P₁ ⟶ T) (r : T ⟶ T') :
    ((c ≫ μ ≫ (a₀ ⊗ₘ a₁)) ≫ (λ_ T).hom) ≫ r =
      (c ≫ μ ≫ ((a₀ ≫ 𝟙 _) ⊗ₘ (a₁ ≫ r))) ≫ (λ_ T').hom := by
  simp only [Category.assoc, ← leftUnitor_naturality, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A unit after a value, carried to a given value. -/
theorem right_unit_equation {S P₀ P₁ T T' U : C} (c : S ⟶ U) (μ : U ⟶ P₀ ⊗ P₁)
    (b₀ : P₀ ⟶ T) (b₁ : P₁ ⟶ 𝟙_ C) (r : T ⟶ T') :
    ((c ≫ μ ≫ (b₀ ⊗ₘ b₁)) ≫ (ρ_ T).hom) ≫ r =
      (c ≫ μ ≫ ((b₀ ≫ r) ⊗ₘ (b₁ ≫ 𝟙 _))) ≫ (ρ_ T').hom := by
  simp only [Category.assoc, ← rightUnitor_naturality, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The braiding between two products in variables, and then in given values. -/
theorem strip_braid_equation [BraidedCategory C] {b bS dS : D} {eq : b ⟶ bS} {cS : bS ⟶ dS}
    {cB : b ⟶ dS} {S₀ S₁ a c a' c' : C} {μ : u.obj b ⟶ a ⊗ c} {μS : u.obj dS ⟶ S₀ ⊗ S₁}
    {s₀ : S₀ ⟶ c} {s₁ : S₁ ⟶ a} {f : a ⟶ a'} {g : c ⟶ c'} {g₀ : c ⟶ c'} {g₁ : a ⟶ a'}
    (hq : cB = eq ≫ cS) (hG : μ ≫ (β_ a c).hom = u.map cB ≫ μS ≫ (s₀ ⊗ₘ s₁))
    (hg₀ : g₀ = g) (hg₁ : g₁ = f) :
    u.map eq ≫ u.map cS ≫ μS ≫ ((s₀ ≫ g₀) ⊗ₘ (s₁ ≫ g₁)) =
      (μ ≫ (f ⊗ₘ g)) ≫ (β_ a' c').hom := by
  subst hg₀ hg₁
  rw [← tensorHom_comp_tensorHom, ← u.map_comp_assoc, ← hq, ← reassoc_of% hG]
  simp only [Category.assoc, BraidedCategory.braiding_naturality]

end Equations

end Squares

variable {A : Type u} [Category.{v} A] (K : PlaneCoordinates F A)
  {u : F.obj (K.planesObj 1) ⥤ A} (ε : K.one ⋙ u ≅ 𝟭 A) {l n : ℕ}

/-- A path from the identity read against an inverse of a unitor. -/
theorem map_unit_symm {hP : ∀ n, P (planes.{w} n)} {u : F.obj (planesObj hP 1) ⥤ A}
    {e g : planes.{w} 1 ⟶ planes.{w} 1} (he : e = 𝟙 _) (γ : Path e g)
    (z : F.obj (planesObj hP 1)) {T : A} (S : u.obj ((planesMap F hP g).obj z) ⟶ T)
    (lam : T ≅ u.obj z)
    (h : ∀ q : Path (𝟙 (planes.{w} 1)) g, (∀ t, q t = γ t) →
      u.map (((F.map (planesObj hP 1) (planesObj hP 1)).map (pathClass q)).app z) ≫ S =
        u.map ((F.mapId (planesObj hP 1)).hom.app z) ≫ lam.inv) :
    u.map (((F.map (planesObj hP 1) (planesObj hP 1)).map (pathClass γ.symm)).app z) ≫
      u.map ((appIdIso he).hom.app z) = S ≫ lam.hom := by
  subst he
  rw [← Category.id_comp S, ← u.map_id, ← map_symm_comp_map γ z, u.map_comp, Category.assoc,
    Category.assoc, reassoc_of% (h γ fun _ => rfl), lam.inv_hom_id, Category.comp_id]
  simp [appIdIso]

/-- A loop at the identity, read. -/
theorem map_loop {hP : ∀ n, P (planes.{w} n)} {u : F.obj (planesObj hP 1) ⥤ A}
    {e : planes.{w} 1 ⟶ planes.{w} 1} (he : e = 𝟙 _) (γ : Path e e)
    (z : F.obj (planesObj hP 1)) (c : u.obj z ⟶ u.obj z)
    (h : ∀ q : Path (𝟙 (planes.{w} 1)) (𝟙 (planes.{w} 1)), (∀ t, q t = γ t) →
      u.map (((F.map (planesObj hP 1) (planesObj hP 1)).map (pathClass q)).app z) ≫
        u.map ((F.mapId (planesObj hP 1)).hom.app z) =
      u.map ((F.mapId (planesObj hP 1)).hom.app z) ≫ c) :
    u.map (((F.map (planesObj hP 1) (planesObj hP 1)).map (pathClass γ)).app z) ≫
      u.map ((appIdIso he).hom.app z) = u.map ((appIdIso he).hom.app z) ≫ c := by
  subst he
  simpa [appIdIso] using h γ fun _ => rfl

namespace PlaneCoordinates

section Reading

/-- A morphism into one coordinate, in the variable. -/
def reading {X : F.Elements} {a : A} (m : X ⟶ K.val a) :
    u.obj ((F.app (X := X.base) (Y := K.planesObj 1) (Hom.base m)).obj X.fibre) ⟶ a :=
  u.map (Hom.fibre m) ≫ ε.hom.app a

/-- A moved morphism is another followed by a map of coordinates, as their readings are. -/
theorem move_eq_comp_lift [u.Faithful] {X : F.Elements} {a b : A} (m : X ⟶ K.val a)
    (n : X ⟶ K.val b) (φ : b ⟶ a)
    (γ : Path (Hom.base m) (Hom.base (Y := K.val b) n))
    (h : u.map (((F.map X.base (K.planesObj 1)).map (pathClass γ.symm)).app X.fibre) ≫
      K.reading ε m = K.reading ε n ≫ φ) :
    Elements.move m γ = n ≫ Elements.lift (K.one.map φ) := by
  rw [comp_lift]
  refine congrArg (Hom.mk _) (u.map_injective ((cancel_mono (ε.hom.app a)).1 ?_))
  have nat : u.map (K.one.map φ) ≫ ε.hom.app a = ε.hom.app b ≫ φ := ε.hom.naturality φ
  simp only [reading, Category.assoc] at h
  erw [u.map_comp, u.map_comp, Category.assoc, Category.assoc, nat]
  exact h

variable [u.Full] [u.Faithful]

/-- An isomorphism on coordinates from one in the variable. -/
def descend {g : planes.{w} l ⟶ planes.{w} 1} {G : (Fin l → A) ⥤ A}
    (e : (K.mult l ⋙ planesMap F K.mem g) ⋙ u ≅ G) :
    K.mult l ⋙ planesMap F K.mem g ≅ G ⋙ K.one :=
  NatIso.ofComponents (fun x => u.preimageIso (e.app x ≪≫ (ε.app (G.obj x)).symm)) fun φ =>
    u.map_injective (by
      have h₁ := e.hom.naturality φ
      have h₂ := ε.inv.naturality (G.map φ)
      simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h₁ h₂
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
        Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.comp_map]
      rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc])

theorem reading_descend {g : planes.{w} l ⟶ planes.{w} 1} {G : (Fin l → A) ⥤ A}
    (e : (K.mult l ⋙ planesMap F K.mem g) ⋙ u ≅ G) (x : Fin l → A) :
    K.reading ε (K.ofNatIso (K.descend ε e) x) = e.hom.app x := by
  simp [reading, descend, ofNatIso]

end Reading

variable {w' : F.obj (K.planesObj n) ⥤ (Fin n → A)}
  (p : ∀ j, planesMap F K.mem (projectHom j) ⋙ u ≅ w' ⋙ Pi.eval _ j)

/-- The variables of given coordinates. -/
def coordsIso : K.mult n ⋙ w' ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x => Pi.isoMk fun j =>
      ((p j).app ((K.mult n).obj x)).symm ≪≫ u.mapIso ((K.projIso j).app x) ≪≫ ε.app (x j))
    fun {x y} φ => funext fun j => by
      have h₁ := (p j).inv.naturality ((K.mult n).map φ)
      have h₂ := congrArg u.map ((K.projIso j).hom.naturality φ)
      have h₃ := ε.hom.naturality (φ j)
      simp only [Functor.comp_map, Pi.eval_map, Functor.map_comp, Functor.id_map] at h₁ h₂ h₃
      exact three_squares h₁ h₂ h₃

/-- A coordinate of a morphism to planes, in the variable. -/
theorem map_fibre_comp_coordsIso {X : F.Elements} {y : Fin n → A} (m : X ⟶ K.pt n y) (j : Fin n)
    (c : X ⟶ K.val (y j)) (hc : m ≫ K.π y j = c) :
    w'.map (Hom.fibre m) j ≫ (K.coordsIso ε p).hom.app y j =
      (p j).inv.app ((F.app (X := X.base) (Y := K.planesObj n) (Hom.base m)).obj X.fibre) ≫
        u.map ((K.compProj (Hom.base m) j (congrArg Hom.base hc)).inv.app X.fibre) ≫
          K.reading ε c := by
  subst hc
  have h₁ := (p j).inv.naturality (Hom.fibre m)
  simp only [Functor.comp_map, Pi.eval_map] at h₁
  exact square_comparison u h₁
    ((K.compProj (Hom.base m) j rfl).app X.fibre) (Hom.fibre (K.π y j)) (ε.hom.app (y j))

/-- The variable of one given coordinate. -/
def oneCoord : K.mult 1 ⋙ u ≅ Pi.eval (fun _ : Fin 1 => A) 0 :=
  Functor.isoWhiskerLeft _ (u.leftUnitor.symm ≪≫
      Functor.isoWhiskerRight (appIdIso (hP := K.mem) planeProj_zero).symm u) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (K.projIso (0 : Fin 1)) u ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ε ≪≫ Functor.rightUnitor _

theorem reading_π_zero (x : Fin 1 → A) :
    K.reading ε (K.π x (0 : Fin 1)) =
      u.map ((appIdIso (F := F) (hP := K.mem) planeProj_zero).hom.app ((K.mult 1).obj x)) ≫
        (K.oneCoord ε).hom.app x := by
  simp [reading, oneCoord, π]
  rfl

section Product

variable [MonoidalCategory A] {w₂ : F.obj (K.planesObj 2) ⥤ (Fin 2 → A)}
  (p₂ : ∀ j, planesMap F K.mem (projectHom j) ⋙ u ≅ w₂ ⋙ Pi.eval _ j)
  (μ : planesMap F K.mem mulMap.toHom ⋙ u ≅ w₂ ⋙ tensorPair A) [u.Full] [u.Faithful]

/-- The multiplication on coordinates. -/
def mulValue : K.mult 2 ⋙ planesMap F K.mem mulMap.toHom ≅ tensorAt 0 1 ⋙ K.one :=
  K.descend ε (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ μ ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (K.coordsIso ε p₂) (tensorPair A) ≪≫ Functor.leftUnitor _)

theorem reading_mulValue (y : Fin 2 → A) :
    K.reading ε (K.ofNatIso (K.mulValue ε p₂ μ) y) =
      μ.hom.app ((K.mult 2).obj y) ≫
        ((K.coordsIso ε p₂).hom.app y 0 ⊗ₘ (K.coordsIso ε p₂).hom.app y 1) := by
  refine (K.reading_descend ε _ y).trans ?_
  simp
  rfl

/-- A coordinate of a morphism to two planes, from its variable. -/
def coordIso (f : planes.{w} l ⟶ planes.{w} 2) (j : Fin 2) {H : F.obj (K.planesObj l) ⥤ A}
    {G : (Fin l → A) ⥤ A} (r : planesMap F K.mem f ⋙ w₂ ⋙ Pi.eval _ j ≅ H)
    (h : K.mult l ⋙ H ≅ G) : CoordIso K f j G :=
  K.descend ε (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (planesReadComp u f (projectHom j) rfl ≪≫ Functor.isoWhiskerLeft _ (p₂ j) ≪≫ r) ≪≫ h)

omit [MonoidalCategory A] in
theorem coord_cancel (f : planes.{w} l ⟶ planes.{w} 2) (j : Fin 2)
    {H : F.obj (K.planesObj l) ⥤ A} {G : (Fin l → A) ⥤ A}
    (r : planesMap F K.mem f ⋙ w₂ ⋙ Pi.eval _ j ≅ H) (h : K.mult l ⋙ H ≅ G) (x : Fin l → A) :
    (p₂ j).inv.app ((planesMap F K.mem f).obj ((K.mult l).obj x)) ≫
        u.map ((K.compProj (X := K.pt l x) f j rfl).inv.app ((K.mult l).obj x)) ≫
          K.reading ε (K.ofNatIso (K.coordIso ε p₂ f j r h) x) =
      r.hom.app ((K.mult l).obj x) ≫ h.hom.app x := by
  refine (congrArg (fun t => _ ≫ _ ≫ t) (K.reading_descend ε _ x)).trans ?_
  simp [planesReadComp]
  erw [← u.map_comp_assoc, Iso.inv_hom_id_app, u.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]

/-- A pair of coordinates multiplied, in the variables. -/
theorem reading_pairTo_mulValue (f : planes.{w} l ⟶ planes.{w} 2)
    {H₀ H₁ : F.obj (K.planesObj l) ⥤ A} {G₀ G₁ : (Fin l → A) ⥤ A}
    (r₀ : planesMap F K.mem f ⋙ w₂ ⋙ Pi.eval _ 0 ≅ H₀) (h₀ : K.mult l ⋙ H₀ ≅ G₀)
    (r₁ : planesMap F K.mem f ⋙ w₂ ⋙ Pi.eval _ 1 ≅ H₁) (h₁ : K.mult l ⋙ H₁ ≅ G₁)
    (x : Fin l → A) :
    K.reading ε (K.pairTo f (K.ofNatIso (K.coordIso ε p₂ f 0 r₀ h₀) x)
        (K.ofNatIso (K.coordIso ε p₂ f 1 r₁ h₁) x) rfl rfl ≫
          K.ofNatIso (K.mulValue ε p₂ μ) (pairObj (G₀.obj x) (G₁.obj x))) =
      u.map ((F.mapComp (D := K.planesObj l) (D' := K.planesObj 2)
          (D'' := K.planesObj 1) f mulMap.toHom _ rfl).hom.app ((K.mult l).obj x)) ≫
        μ.hom.app ((planesMap F K.mem f).obj ((K.mult l).obj x)) ≫
          ((r₀.hom.app ((K.mult l).obj x) ≫ h₀.hom.app x) ⊗ₘ
            (r₁.hom.app ((K.mult l).obj x) ≫ h₁.hom.app x)) := by
  set m := K.pairTo f (K.ofNatIso (K.coordIso ε p₂ f 0 r₀ h₀) x)
    (K.ofNatIso (K.coordIso ε p₂ f 1 r₁ h₁) x) rfl rfl
  have hm := μ.hom.naturality (Hom.fibre m)
  have e₀ := (K.map_fibre_comp_coordsIso ε p₂ m 0 _ (K.pairTo_π_zero _ _ _ _ _)).trans
    (K.coord_cancel ε p₂ f 0 r₀ h₀ x)
  have e₁ := (K.map_fibre_comp_coordsIso ε p₂ m 1 _ (K.pairTo_π_one _ _ _ _ _)).trans
    (K.coord_cancel ε p₂ f 1 r₁ h₁ x)
  exact square_composite u _ hm (K.reading_mulValue ε p₂ μ _)
    ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (fun s t => s ⊗ₘ t) e₀ e₁))

variable {w₃ : F.obj (K.planesObj 3) ⥤ (Fin 3 → A)}
  (p₃ : ∀ j, planesMap F K.mem (projectHom j) ⋙ u ≅ w₃ ⋙ Pi.eval _ j)

/-- A functor of the variables, on coordinates. -/
def functorCoord (G : (Fin n → A) ⥤ A) : K.mult n ⋙ w' ⋙ G ≅ G :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (K.coordsIso ε p) G ≪≫ G.leftUnitor

omit [MonoidalCategory A] [u.Full] [u.Faithful] in
theorem functorCoord_app (G : (Fin n → A) ⥤ A) (x : Fin n → A) :
    (K.functorCoord ε p G).hom.app x = G.map ((K.coordsIso ε p).hom.app x) := by
  simp [functorCoord]

/-- A constant of the variables, on coordinates. -/
def constCoord (a : A) : K.mult n ⋙ (Functor.const _).obj a ≅ (Functor.const _).obj a :=
  NatIso.ofComponents fun _ => Iso.refl _

include ε p₂ p₃ in
/-- **Cells of strips from readings in variables.** -/
theorem exists_stripCells [BraidedCategory A] [BalancedBraided A] {cA cL cR cB}
    (G : GeneratorCells u w₂ w₃ (planesMap F K.mem unitMap.toHom) (planesMap F K.mem mulMap.toHom)
      (planesMap F K.mem mulLeftMap.toHom) (planesMap F K.mem mulRightMap.toHom)
      (planesMap F K.mem unitLeftMap.toHom) (planesMap F K.mem unitRightMap.toHom)
      (planesMap F K.mem swapMap.toHom) cA cL cR cB)
    (hA : ∀ (q : Path (mulLeftMap.toHom.{w} ≫ mulMap.toHom) (mulRightMap.toHom ≫ mulMap.toHom)),
      (∀ t, q t = (assocIsotopy t).toHom) → ∀ z,
      (F.mapComp (D := K.planesObj 3) (D' := K.planesObj 2) (D'' := K.planesObj 1)
          mulLeftMap.toHom mulMap.toHom _ rfl).hom.app z ≫ cA z =
        ((F.map (K.planesObj 3) (K.planesObj 1)).map (pathClass q)).app z ≫
          (F.mapComp (D := K.planesObj 3) (D' := K.planesObj 2) (D'' := K.planesObj 1)
            mulRightMap.toHom mulMap.toHom _ rfl).hom.app z)
    (hL : ∀ (q : Path (𝟙 (planes.{w} 1)) (unitLeftMap.toHom ≫ mulMap.toHom)),
      (∀ t, q t = (unitIsotopy .exp t).toHom) → ∀ z,
      ((F.map (K.planesObj 1) (K.planesObj 1)).map (pathClass q)).app z ≫
        (F.mapComp (D := K.planesObj 1) (D' := K.planesObj 2) (D'' := K.planesObj 1)
          unitLeftMap.toHom mulMap.toHom _ rfl).hom.app z ≫ cL z =
      (F.mapId (K.planesObj 1)).hom.app z)
    (hR : ∀ (q : Path (𝟙 (planes.{w} 1)) (unitRightMap.toHom ≫ mulMap.toHom)),
      (∀ t, q t = (unitIsotopy .negExp t).toHom) → ∀ z,
      ((F.map (K.planesObj 1) (K.planesObj 1)).map (pathClass q)).app z ≫
        (F.mapComp (D := K.planesObj 1) (D' := K.planesObj 2) (D'' := K.planesObj 1)
          unitRightMap.toHom mulMap.toHom _ rfl).hom.app z ≫ cR z =
      (F.mapId (K.planesObj 1)).hom.app z)
    (hB : ∀ (q : Path mulMap.toHom.{w} (swapMap.toHom ≫ mulMap.toHom)),
      (∀ t, q t = (braidIsotopy t).toHom) → ∀ z,
      cB z = ((F.map (K.planesObj 2) (K.planesObj 1)).map (pathClass q)).app z ≫
        (F.mapComp (D := K.planesObj 2) (D' := K.planesObj 2) (D'' := K.planesObj 1)
          swapMap.toHom mulMap.toHom _ rfl).hom.app z)
    (hT : ∀ (q : Path (𝟙 (planes.{w} 1)) (𝟙 (planes.{w} 1))),
      (∀ t, q t = (rotationIsotopy t).toHom) → ∀ z,
      u.map (((F.map (K.planesObj 1) (K.planesObj 1)).map (pathClass q)).app z) ≫
        u.map ((F.mapId (K.planesObj 1)).hom.app z) =
      u.map ((F.mapId (K.planesObj 1)).hom.app z) ≫ (BalancedBraided.twist (u.obj z)).hom) :
    ∃ C : StripCells K, C.mul = K.mulValue ε p₂ G.mulIso := by
  let V : StripValues K :=
    { mul := K.mulValue ε p₂ G.mulIso
      unit := K.descend ε (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.unitIso ≪≫
        K.constCoord (𝟙_ A))
      left₀ := K.coordIso ε p₂ _ 0 G.left₀ (K.functorCoord ε p₃ (tensorAt 0 1))
      left₁ := K.coordIso ε p₂ _ 1 G.left₁ (K.functorCoord ε p₃ (Pi.eval _ 2))
      right₀ := K.coordIso ε p₂ _ 0 G.right₀ (K.functorCoord ε p₃ (Pi.eval _ 0))
      right₁ := K.coordIso ε p₂ _ 1 G.right₁ (K.functorCoord ε p₃ (tensorAt 1 2))
      unitLeft₀ := K.coordIso ε p₂ _ 0 G.unitLeft₀ (K.constCoord _)
      unitLeft₁ := K.coordIso ε p₂ _ 1 G.unitLeft₁ (K.oneCoord ε)
      unitRight₀ := K.coordIso ε p₂ _ 0 G.unitRight₀ (K.oneCoord ε)
      unitRight₁ := K.coordIso ε p₂ _ 1 G.unitRight₁ (K.constCoord _)
      swap₀ := K.coordIso ε p₂ _ 0 G.swap₀ (K.functorCoord ε p₂ (Pi.eval _ 1))
      swap₁ := K.coordIso ε p₂ _ 1 G.swap₁ (K.functorCoord ε p₂ (Pi.eval _ 0)) }
  refine ⟨{ toStripValues := V, assoc := ?_, unit_left := ?_, unit_right := ?_, braiding := ?_,
            twist := ?_ }, rfl⟩
  · intro x g γ hγ
    rw [← Category.assoc]
    obtain rfl : g = Hom.base (V.leftHom x ≫ V.mulHom _ _) := by
      rw [← γ.target, hγ 1, unitInterval.symm_one]
      exact planesAssocPath.source
    refine K.move_eq_comp_lift ε _ _ _ γ ?_
    refine (congrArg (_ ≫ ·) (K.reading_pairTo_mulValue ε p₂ G.mulIso _ _ _ _ _ x)).trans ?_
    refine Eq.trans ?_
      (congrArg (· ≫ _) (K.reading_pairTo_mulValue ε p₂ G.mulIso _ _ _ _ _ x)).symm
    exact strip_assoc_equation u
      (hA γ.symm (fun t => (hγ (σ t)).trans (by rw [unitInterval.symm_symm]))
      _) (G.assoc _) (K.functorCoord_app ε p₃ _ x) (K.functorCoord_app ε p₃ _ x)
      (K.functorCoord_app ε p₃ _ x) (K.functorCoord_app ε p₃ _ x)
  · intro x g γ hγ
    rw [← Category.assoc]
    obtain rfl : g = Hom.base (V.unitLeftHom x ≫ V.mulHom _ _) := by
      rw [← γ.target, hγ 1]
      exact planesLeftUnitPath.target
    refine K.move_eq_comp_lift ε _ _ _ γ ?_
    refine (congrArg (_ ≫ ·) (K.reading_π_zero ε x)).trans ?_
    refine Eq.trans ?_
      (congrArg (· ≫ _) (K.reading_pairTo_mulValue ε p₂ G.mulIso _ _ _ _ _ x)).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_unit_symm planeProj_zero γ
      ((K.mult 1).obj x) _ (λ_ _) fun q hq => unit_raw u
        (hL q (fun t => (hq t).trans (hγ t)) _) (G.unit_left _) (λ_ _).inv_hom_id)).trans ?_)
    exact left_unit_equation (C := A) _ _ _ _ _
  · intro x g γ hγ
    rw [← Category.assoc]
    obtain rfl : g = Hom.base (V.unitRightHom x ≫ V.mulHom _ _) := by
      rw [← γ.target, hγ 1]
      exact planesRightUnitPath.target
    refine K.move_eq_comp_lift ε _ _ _ γ ?_
    refine (congrArg (_ ≫ ·) (K.reading_π_zero ε x)).trans ?_
    refine Eq.trans ?_
      (congrArg (· ≫ _) (K.reading_pairTo_mulValue ε p₂ G.mulIso _ _ _ _ _ x)).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_unit_symm planeProj_zero γ
      ((K.mult 1).obj x) _ (ρ_ _) fun q hq => unit_raw u
        (hR q (fun t => (hq t).trans (hγ t)) _) (G.unit_right _) (ρ_ _).inv_hom_id)).trans ?_)
    exact right_unit_equation (C := A) _ _ _ _ _
  · intro a b g γ hγ
    obtain rfl : g = Hom.base (V.mulHom a b) := by
      rw [← γ.target, hγ 1, unitInterval.symm_one]
      exact (congrArg PlanesEmbedding.toHom braidIsotopy_zero)
    refine K.move_eq_comp_lift ε _ _ _ γ ?_
    refine (congrArg (_ ≫ ·) (K.reading_pairTo_mulValue ε p₂ G.mulIso _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (K.reading_mulValue ε p₂ G.mulIso _)).symm
    exact strip_braid_equation u
      (hB γ.symm (fun t => (hγ (σ t)).trans (by rw [unitInterval.symm_symm]))
      _) (G.braid _) (K.functorCoord_app ε p₂ _ _) (K.functorCoord_app ε p₂ _ _)
  · intro x g γ hγ
    obtain rfl : g = Hom.base (K.π x (0 : Fin 1)) := by
      rw [← γ.target, hγ 1, unitInterval.symm_one, show rotationIsotopy 0 = PlanesEmbedding.refl 1
        from PlanesEmbedding.ext' rfl (funext fun _ => by
          simp [rotationIsotopy, turn, PlaneMap.rot_zero, PlanesEmbedding.refl]),
        PlanesEmbedding.toHom_refl]
      exact planeProj_zero.symm
    refine K.move_eq_comp_lift ε _ _ _ γ ?_
    refine (congrArg (_ ≫ ·) (K.reading_π_zero ε x)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_loop planeProj_zero γ.symm
      ((K.mult 1).obj x) _ fun q hq => hT q (fun t => (hq t).trans ((hγ (σ t)).trans
        (by rw [unitInterval.symm_symm]))) _)).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ _) (K.reading_π_zero ε x)).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (BalancedBraided.twist_naturality _).symm).trans (Category.assoc _ _ _).symm)

end Product

end PlaneCoordinates

end FactorizationHomology.Bridge
