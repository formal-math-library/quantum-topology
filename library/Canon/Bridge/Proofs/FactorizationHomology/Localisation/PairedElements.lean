/-
The elements of pairs of a functor of pairs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.PairFilling
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingUnion

/-!
# Elements of pairs

The picks of a pair are morphisms of elements, and the comparison by which a morphism carries pairs
to pairs is the morphism of elements with the picks of the source, the second one carried.

* `DiskFunctor.Elements.carry_comp_map`: a carried map after a composite.
* `DiskFunctor.PairedFunctor.fstMor`, `sndMor`: the picks; `pairMapMor`: the comparison;
  `pairMapMor_fstMor`, `pairMapMor_sndMor`: its picks.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

open Elements

universe w vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {W : DiskFunctor.{w, w + 1} hC P}

/-- A carried object, through a composite and a map, is a morphism carried. -/
theorem Elements.carry_comp_map {D X Y : {D : C // P D}} (k : D.1 ⟶ X.1) (g : X.1 ⟶ Y.1)
    (h : D.1 ⟶ Y.1) (w : k ≫ g = h) {o : W.obj D} {o' : W.obj X} (θ : (W.app k).obj o ⟶ o') :
    carry h o ≫ lift ((W.mapComp k g h w).hom.app o ≫ (W.app g).map θ) =
      (⟨k, θ⟩ : Hom (F := W) ⟨D, o⟩ ⟨X, o'⟩) ≫ carry g o' := by
  rw [← lift_comp_lift, ← Category.assoc, carry_comp, Category.assoc, carry_natural,
    ← Category.assoc]
  refine congrArg (· ≫ carry g o') ((comp_lift _ _).trans ?_)
  exact congrArg (Hom.mk (X := ⟨D, o⟩) (Y := ⟨X, o'⟩) k) (Category.id_comp θ)

/-- A map to a carried object and a path of the carrying morphism compare along the path. -/
theorem Elements.comp_map_path {T : W.Elements} {X Y : {D : C // P D}} {f f' : X.1 ⟶ Y.1}
    (Γ : Path f f') {z : W.obj X} {a : W.obj Y} (n : T ⟶ ⟨Y, a⟩)
    (n' : T ⟶ ⟨Y, (W.app f').obj z⟩)
    [IsIso (Hom.fibre (Y := ⟨Y, a⟩) n)] [IsIso (Hom.fibre (Y := ⟨Y, (W.app f').obj z⟩) n')]
    (l : T ⟶ ⟨X, z⟩) {φ : a ⟶ (W.app f).obj z} (hφ : n ≫ lift φ = l ≫ carry f z)
    (hn' : n' = l ≫ carry f' z)
    (δ : Path (Hom.base (Y := ⟨Y, a⟩) n) (Hom.base (Y := ⟨Y, (W.app f').obj z⟩) n'))
    (ht : ∀ t, δ t = Hom.base l ≫ Γ t) :
    φ ≫ ((W.map X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk Γ)).app z =
      (pathCompare n n' δ).hom := by
  rw [← pathCompare_carry, ← pathCompare_natural l δ Γ (m := carry f z) (m' := carry f' z)
    (g := 𝟙 _) hφ (by rw [lift_id, hn']; exact Category.comp_id _) ht, Category.comp_id]

theorem Pairing.isIso_comp_toAlong {X Y Z V : {D : C // P D}} (π : W.Pairing X Y Z)
    {T : W.Elements} {x : W.obj X} {y : W.obj Y} (n : T ⟶ π.pt x y) (hn : IsIso (Hom.fibre n))
    (f : Z.1 ⟶ V.1) : IsIso (Hom.fibre (n ≫ π.toAlong x y f)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ hn (π.isIso_toAlong f)

namespace PairedFunctor

variable {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P' : C' → Prop} {Φ : C' ⥤ C} {hP : ∀ U, P' U → P (Φ.obj U)} {A : {D : C // P D}}
  (Ψ : PairedFunctor W Φ hP A) {U U' : {U : C' // P' U}} (a : U.1 ⟶ U'.1)
  (z : W.obj A × W.obj (comapObj Φ hP U))

/-- The first pick of a pair, as a morphism of elements. -/
def fstMor (U : {U : C' // P' U}) (z : W.obj A × W.obj (comapObj Φ hP U)) :
    (⟨Ψ.over U, (Ψ.pair U).obj z⟩ : W.Elements) ⟶ ⟨A, z.1⟩ :=
  ⟨Ψ.fst.app U.1, (Ψ.projFst U).hom.app z⟩

/-- The second pick of a pair, as a morphism of elements. -/
def sndMor (U : {U : C' // P' U}) (z : W.obj A × W.obj (comapObj Φ hP U)) :
    (⟨Ψ.over U, (Ψ.pair U).obj z⟩ : W.Elements) ⟶ ⟨comapObj Φ hP U, z.2⟩ :=
  ⟨Ψ.snd.app U.1, (Ψ.projSnd U).hom.app z⟩

/-- A pair carried to a pair. -/
def pairMapMor : (⟨Ψ.over U, (Ψ.pair U).obj z⟩ : W.Elements) ⟶
    ⟨Ψ.over U', (Ψ.pair U').obj (z.1, (W.app (Φ.map a)).obj z.2)⟩ :=
  ⟨Ψ.functor.map a, (Ψ.pairIso a).hom.app z⟩

theorem pairMapMor_fstMor :
    Ψ.pairMapMor a z ≫ Ψ.fstMor U' (z.1, (W.app (Φ.map a)).obj z.2) = Ψ.fstMor U z := by
  refine (Hom.comp_eq _ _ (Ψ.fst_map a)).trans (congrArg (Hom.mk _) ?_)
  exact chain (q := (W.mapComp _ _ _ (Ψ.fst_map a)).app _)
    (J := (Ψ.projFst U').app (z.1, _)) (Ψ.map_fst_pairIso a z)
where
  chain {D : Type _} [Category D] {o₀ o₁ o₂ o₃ : D} {q : o₀ ≅ o₁} {J : o₂ ≅ o₃}
      {π : o₀ ⟶ o₃}
      {m : o₁ ⟶ o₂} (e : m = (q.inv ≫ π) ≫ J.inv) : q.hom ≫ m ≫ J.hom = π := by
    simp [e]

theorem pairMapMor_sndMor :
    Ψ.pairMapMor a z ≫ Ψ.sndMor U' (z.1, (W.app (Φ.map a)).obj z.2) =
      Ψ.sndMor U z ≫
        carry (X := comapObj Φ hP U) (Y := comapObj Φ hP U') (Φ.map a) z.2 := by
  have hb : Ψ.functor.map a ≫ Ψ.snd.app U'.1 = Ψ.snd.app U.1 ≫ Φ.map a :=
    Ψ.snd.naturality a
  refine (Hom.comp_eq _ _ rfl).trans (Eq.trans ?_ (Hom.comp_eq _ _ hb.symm).symm)
  refine congrArg (Hom.mk _) ?_
  exact chain (q := (W.mapComp _ _ _ rfl).app _) (J := (Ψ.projSnd U').app (z.1, _))
    (r := (W.mapComp _ _ _ hb.symm).hom.app _) (Ψ.map_snd_pairIso a z)
where
  chain {D : Type _} [Category D] {o₀ o₁ o₂ o₃ o₄ : D} {q : o₀ ≅ o₁}
      {J : o₂ ≅ o₃} {r : o₀ ⟶ o₄} {π : o₄ ⟶ o₃} {m : o₁ ⟶ o₂}
      (e : m = ((q.inv ≫ r) ≫ π) ≫ J.inv) :
      q.hom ≫ m ≫ J.hom = r ≫ π ≫ 𝟙 o₃ := by
    simp [e]

/-- A carried pair, through a composite and the comparison, is the pair carried on. -/
theorem carry_pairMapMor {Y : {D : C // P D}} (g : (Ψ.over U').1 ⟶ Y.1)
    (f : (Ψ.over U).1 ⟶ Y.1)
    (w : Ψ.functor.map a ≫ g = f) :
    carry f ((Ψ.pair U).obj z) ≫
        lift ((W.mapComp (D := Ψ.over U) (D' := Ψ.over U') (D'' := Y) (Ψ.functor.map a) g f
            w).hom.app
            ((Ψ.pair U).obj z) ≫ (W.app g).map ((Ψ.pairIso a).hom.app z)) =
      Ψ.pairMapMor a z ≫ carry g _ :=
  carry_comp_map _ g f w _

end PairedFunctor

end FactorizationHomology.Bridge.DiskFunctor

end
