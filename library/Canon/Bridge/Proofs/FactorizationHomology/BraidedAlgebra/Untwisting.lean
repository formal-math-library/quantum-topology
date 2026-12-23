/-
Strips on coordinates give a balanced multiplication at round discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripTriangles
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.NaturalTwists

/-!
# Untwisting the cells of strips

The isomorphisms of strips on coordinates differ from the words of one multiplication and one unit
by natural automorphisms. The multiplication and the unit can be changed so that the unitors are
met up to one scalar; the triangles then show that nothing is left, so the multiplication at round
discs is balanced.

## Main definitions

* `StripMultiplication.retwist`: a multiplication and a unit changed by natural automorphisms.

## Main results

* `FactorizationHomology.Bridge.StripCells.exists_hasCells_retwist`: the automorphisms.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A}

omit [MonoidalCategory A] in
/-- Endomorphisms that commute through an identity agree. -/
theorem eq_of_comm_id {p : A} {f k u v : p ⟶ p} (e : k ≫ v = u ≫ f) (hk : k = 𝟙 p)
    (hf : f = 𝟙 p) : u = v := by
  subst hk hf
  simpa using e.symm

omit [MonoidalCategory A] in
/-- A morphism of triples from its three components. -/
def tripleHom {a a' b b' c c' : A} (f : a ⟶ a') (g : b ⟶ b') (k : c ⟶ c') :
    (Fin.cons a (pairObj b c) : Fin 3 → A) ⟶ Fin.cons a' (pairObj b' c') :=
  Fin.cases (motive := fun i => (Fin.cons a (pairObj b c) : Fin 3 → A) i ⟶
      (Fin.cons a' (pairObj b' c') : Fin 3 → A) i) f
    fun i => (pairHom g k : pairObj b c ⟶ pairObj b' c') i

omit [MonoidalCategory A] in
/-- Two natural families over one morphism differ by a natural automorphism. -/
theorem exists_auto_of [K.one.Full] [K.one.Faithful] {l : ℕ} {G : (Fin l → A) ⥤ A}
    {m : ∀ x, K.pt l x ⟶ K.val (G.obj x)} (hm : K.IsNaturalHom G m)
    (hi : ∀ x, IsIso (Hom.fibre (m x)))
    {f : planes.{w} l ⟶ planes.{w} 1}
    (e : K.mult l ⋙ F.app (X := K.planesObj l) (Y := K.planesObj 1) f ≅ G ⋙ K.one)
    (hb : ∀ x, f = Hom.base (m x)) :
    ∃ φ : G ≅ G, ∀ x, K.ofNatIso e x = m x ≫ Elements.lift (K.one.map (φ.hom.app x)) :=
  hm.exists_auto (isNaturalHom_ofNatIso e) fun x => (hb x).symm

/-- A natural automorphism of the only variable, as one of the identity functor. -/
def autoOfEval (φ : Pi.eval (fun _ : Fin 1 => A) 0 ≅ Pi.eval (fun _ : Fin 1 => A) 0) :
    𝟭 A ≅ 𝟭 A :=
  NatIso.ofComponents (fun a => φ.app (Fin.cons a Fin.elim0)) fun {a b} f =>
    φ.hom.naturality (Fin.cases (motive := fun i => (Fin.cons a Fin.elim0 : Fin 1 → A) i ⟶
      (Fin.cons b Fin.elim0 : Fin 1 → A) i) f fun i => i.elim0)

theorem swapMap_comp_planeProj (j : Fin 2) :
    swapMap.toHom.{w} ≫ planeProj j = planeProj ((swapFirst 0).symm j) := by
  rw [← spreadConfig_relabel_swapFirst, spreadConfig_relabel_toHom,
    pick_comp _ _ (swapFirst 0).symm.injective (Function.injective_of_subsingleton _)]
  rfl

namespace StripMultiplication

variable (S : StripMultiplication K) {l : ℕ}

/-- The multiplication and the unit followed by natural automorphisms. -/
def retwist (p q : 𝟭 A ≅ 𝟭 A) (k : 𝟙_ A ≅ 𝟙_ A) : StripMultiplication K where
  mul := S.mul ≪≫ Functor.isoWhiskerRight (NatIso.ofComponents
    (F := tensorAt 0 1) (G := tensorAt 0 1) (fun x => p.app (x 0) ⊗ᵢ q.app (x 1)) fun f => by
      show (f 0 ⊗ₘ f 1) ≫ (p.hom.app _ ⊗ₘ q.hom.app _) = (p.hom.app _ ⊗ₘ q.hom.app _) ≫ (f 0 ⊗ₘ f 1)
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      exact congrArg₂ (· ⊗ₘ ·) (p.hom.naturality _) (q.hom.naturality _)) K.one
  unit := S.unit ≪≫ Functor.isoWhiskerRight ((Functor.const _).mapIso k) K.one

theorem retwist_mulS (p q : 𝟭 A ≅ 𝟭 A) (k : 𝟙_ A ≅ 𝟙_ A) (x : Fin 2 → A) :
    (S.retwist p q k).mulS x =
      S.mulS x ≫ Elements.lift (K.one.map (p.app (x 0) ⊗ᵢ q.app (x 1)).hom) :=
  (Elements.comp_lift (S.mulS x) (K.one.map (p.app (x 0) ⊗ᵢ q.app (x 1)).hom)).symm

omit [MonoidalCategory A] in
/-- The automorphism of a pair given by two automorphisms of the variable. -/
def pairAuto (p q : 𝟭 A ≅ 𝟭 A) (x : Fin 2 → A) : x ⟶ x :=
  Fin.cases (motive := fun i => x i ⟶ x i) (p.hom.app (x 0))
    (Fin.cases (motive := fun i => x i.succ ⟶ x i.succ) (q.hom.app (x 1)) fun i => i.elim0)

/-- The changed multiplication is the given one on changed variables. -/
theorem retwist_mul_app (p q : 𝟭 A ≅ 𝟭 A) (k : 𝟙_ A ≅ 𝟙_ A) (x : Fin 2 → A) :
    (S.retwist p q k).mul.hom.app x =
      (F.app (X := K.planesObj 2) (Y := K.planesObj 1) mulMap.toHom).map
        ((K.mult 2).map (pairAuto p q x)) ≫ S.mul.hom.app x :=
  (S.mul.hom.naturality (pairAuto p q x)).symm

theorem retwist_unitS (p q : 𝟭 A ≅ 𝟭 A) (k : 𝟙_ A ≅ 𝟙_ A) (x : Fin l → A) :
    (S.retwist p q k).unitS x = S.unitS x ≫ Elements.lift (K.one.map k.hom) :=
  (congrArg (_ ≫ ·) (Elements.comp_lift (K.ofNatIso S.unit Fin.elim0) (K.one.map k.hom)).symm).trans
    (Category.assoc _ _ _).symm

instance isIso_fibre_unitS (x : Fin l → A) : IsIso (Hom.fibre (S.unitS x)) :=
  PlaneMultiplication.isIso_fibre_comp _ _

instance isIso_fibre_sel_mulS (s : Fin 2 → Fin l) (hs : Function.Injective s) (x : Fin l → A) :
    IsIso (Hom.fibre (K.sel s hs x _ (fun _ => rfl) ≫ S.mulS fun j => x (s j))) :=
  PlaneMultiplication.isIso_fibre_comp _ _

theorem isNaturalHom_sel_mulS (s : Fin 2 → Fin l) (hs : Function.Injective s) :
    K.IsNaturalHom (tensorAt (s 0) (s 1))
      fun x => K.sel s hs x _ (fun _ => rfl) ≫ S.mulS fun j => x (s j) := fun φ => by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (K.lift_comp_sel hs φ)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (K.lift_comp_ofNatIso S.mul _)).trans ?_)
  exact (Category.assoc _ _ _).symm

theorem isNaturalHom_unitS : K.IsNaturalHom ((Functor.const (Fin l → A)).obj (𝟙_ A))
    fun x => S.unitS x := fun φ => by
  refine (S.comp_unitS _).trans ?_
  exact ((congrArg (fun z => S.unitS _ ≫ Elements.lift z) (K.one.map_id _)).trans
    ((congrArg (S.unitS _ ≫ ·) (lift_id _)).trans (Category.comp_id _))).symm

omit [MonoidalCategory A] in
/-- A composite of two maps after a morphism, at once. -/
theorem comp_lift_split {X : F.Elements} {a b c : A} (m : X ⟶ K.val a) {φ : a ⟶ b} {ψ : b ⟶ c}
    {χ : a ⟶ c} (h : φ ≫ ψ = χ) :
    m ≫ Elements.lift (K.one.map χ) =
      (m ≫ Elements.lift (K.one.map φ)) ≫ Elements.lift (K.one.map ψ) := by
  subst h
  simp [Category.assoc, lift_comp_lift]

theorem tensor_inv_hom_self {a b : A} (φ₀ : a ≅ a) (ψ₀ : b ≅ b) :
    (φ₀.inv ≫ φ₀.hom) ⊗ₘ (ψ₀.inv ≫ ψ₀.hom) = 𝟙 (a ⊗ b) := by
  simp

theorem tensor_inv_hom_left {a b b' : A} (φ₀ : a ≅ a) (ψ : b ⟶ b') :
    (φ₀.inv ≫ φ₀.hom) ⊗ₘ ψ = a ◁ ψ := by
  simp

variable (K) in
omit [MonoidalCategory A] in
theorem swapS_π_zero (a b : A) :
    swapS K a b ≫ K.π (pairObj b a) 0 = K.π (pairObj a b) 1 :=
  (K.sel_π _ _ _ _ 0).trans (K.πTo_rfl _ _)

variable (K) in
omit [MonoidalCategory A] in
theorem swapS_π_one (a b : A) :
    swapS K a b ≫ K.π (pairObj b a) 1 = K.π (pairObj a b) 0 :=
  (K.sel_π _ _ _ _ 1).trans (K.πTo_rfl _ _)

/-- A map of a product, past automorphisms of the factors. -/
theorem comp_tensor_split {X : F.Elements} {a a' b b' : A} (m : X ⟶ K.val (a ⊗ b)) (φ₀ : a ≅ a)
    (ψ₀ : b ≅ b) (φ : a ⟶ a') (ψ : b ⟶ b') :
    m ≫ Elements.lift (K.one.map (φ ⊗ₘ ψ)) =
      (m ≫ Elements.lift (K.one.map (φ₀.hom ⊗ₘ ψ₀.hom))) ≫
        Elements.lift (K.one.map ((φ₀.inv ≫ φ) ⊗ₘ (ψ₀.inv ≫ ψ))) := by
  simp [Category.assoc, lift_comp_lift, ← K.one.map_comp]

/-- Automorphisms of two factors cancel after a morphism. -/
theorem comp_tensor_cancel {X : F.Elements} {a b : A} (m : X ⟶ K.val (a ⊗ b)) (φ₀ : a ≅ a)
    (ψ₀ : b ≅ b) :
    (m ≫ Elements.lift (K.one.map (φ₀ ⊗ᵢ ψ₀).hom)) ≫
      Elements.lift (K.one.map (φ₀.symm ⊗ᵢ ψ₀.symm).hom) = m := by
  rw [Category.assoc, lift_comp_lift, ← K.one.map_comp]
  refine (congrArg (fun z => m ≫ Elements.lift (K.one.map z)) (φ₀ ⊗ᵢ ψ₀).hom_inv_id).trans ?_
  rw [K.one.map_id, lift_id, Category.comp_id]

/-- A morphism into two planes followed by the multiplication before retwisting. -/
theorem comp_mulS_eq (p q : 𝟭 A ≅ 𝟭 A) (k : 𝟙_ A ≅ 𝟙_ A) {X : F.Elements} {a a' b b' : A}
    {f : X ⟶ K.pt 2 (pairObj a b)} {g : X ⟶ K.pt 2 (pairObj a' b')} {φ : a ⟶ a'} {ψ : b ⟶ b'}
    (h : g = f ≫ Elements.lift ((K.mult 2).map (pairHom φ ψ))) :
    g ≫ S.mulS (pairObj a' b') = (f ≫ (S.retwist p q k).mulS (pairObj a b)) ≫
      Elements.lift (K.one.map ((p.inv.app a ≫ φ) ⊗ₘ (q.inv.app b ≫ ψ))) := by
  subst h
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (f ≫ ·) ((K.lift_comp_ofNatIso S.mul (pairHom φ ψ)).trans ?_)
  exact (comp_tensor_split (S.mulS (pairObj a b)) (p.app a) (q.app b) φ ψ).trans
    (congrArg (· ≫ _) (S.retwist_mulS p q k (pairObj a b)).symm)

omit [MonoidalCategory A] in
/-- A morphism into two planes from another one by maps of its coordinates. -/
theorem eq_comp_pairHom {X : F.Elements} {a a' b b' : A} (f : X ⟶ K.pt 2 (pairObj a b))
    (g : X ⟶ K.pt 2 (pairObj a' b')) (φ : a ⟶ a') (ψ : b ⟶ b')
    (h₀ : g ≫ K.π (pairObj a' b') 0 =
      (f ≫ K.π (pairObj a b) 0) ≫ Elements.lift (K.one.map φ))
    (h₁ : g ≫ K.π (pairObj a' b') 1 =
      (f ≫ K.π (pairObj a b) 1) ≫ Elements.lift (K.one.map ψ)) :
    g = f ≫ Elements.lift ((K.mult 2).map (pairHom φ ψ)) :=
  K.hom_ext (Fin.cases
    (h₀.trans (((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
      (K.lift_comp_π (pairHom φ ψ) 0)).trans (Category.assoc _ _ _).symm)).symm))
    (Fin.cases
      (h₁.trans (((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
        (K.lift_comp_π (pairHom φ ψ) 1)).trans (Category.assoc _ _ _).symm)).symm))
      fun i => i.elim0))

omit [MonoidalCategory A] in
/-- A row relation between twisted morphisms, untwisted. -/
theorem rowEq_untwist {a b a' b' : A} {x : Fin l → A} {R : K.pt l x ⟶ K.val b}
    {L : K.pt l x ⟶ K.val a} (φ : a ≅ a') (α₀ : a' ≅ b') (ψ : b ≅ b')
    (h : RowEq (R ≫ Elements.lift (K.one.map ψ.hom))
      ((L ≫ Elements.lift (K.one.map φ.hom)) ≫ Elements.lift (K.one.map α₀.hom))) :
    RowEq R (L ≫ Elements.lift (K.one.map (φ ≪≫ α₀ ≪≫ ψ.symm).hom)) := by
  have h' := h.comp_lift ψ.inv
  simp only [Category.assoc, lift_comp_lift, ← K.one.map_comp, Iso.hom_inv_id, K.one.map_id,
    lift_id, Category.comp_id] at h'
  exact h'

omit [MonoidalCategory A] in
/-- An equation between twisted morphisms, untwisted. -/
theorem eq_untwist {X : F.Elements} {a b a' b' : A} {R : X ⟶ K.val b} {L : X ⟶ K.val a}
    (φ : a ≅ a') (β₀ : a' ≅ b') (ψ : b ≅ b')
    (h : R ≫ Elements.lift (K.one.map ψ.hom) =
      (L ≫ Elements.lift (K.one.map φ.hom)) ≫ Elements.lift (K.one.map β₀.hom)) :
    R = L ≫ Elements.lift (K.one.map (φ ≪≫ β₀ ≪≫ ψ.symm).hom) := by
  have h' := congrArg (· ≫ Elements.lift (K.one.map ψ.inv)) h
  simp only [Category.assoc, lift_comp_lift, ← K.one.map_comp, Iso.hom_inv_id, K.one.map_id,
    lift_id, Category.comp_id] at h'
  exact h'

variable {S}

/-- With cells twisted by automorphisms of this form, the twists are trivial. -/
theorem HasCells.of_twisted [BraidedCategory A] [BalancedBraided A] [K.one.Full]
    [K.one.Faithful] {α' : ∀ a b c : A, (a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)}
    {β' : ∀ a b : A, a ⊗ b ≅ b ⊗ a} {X X' : ∀ a b : A, a ⊗ b ≅ a ⊗ b} {V U : ∀ a : A, a ≅ a}
    {k : 𝟙_ A ≅ 𝟙_ A}
    (h : S.HasCells α' (fun a => λ_ a) (fun a => whiskerLeftIso a k ≪≫ ρ_ a) β'
      fun a => BalancedBraided.twist a)
    (hα : ∀ a b c, (α' a b c).hom = (X a b).hom ▷ c ≫ (α_ a b c).hom ≫ a ◁ (X' b c).hom)
    (hβ : ∀ a b, (β' a b).hom = ((V a).hom ⊗ₘ (U b).hom) ≫ (β_ a b).hom) :
    S.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b)
      fun a => BalancedBraided.twist a := by
  have first : ∀ a b, (α' (𝟙_ A) a b).hom ≫ (λ_ (a ⊗ b)).hom = (λ_ a).hom ▷ b :=
    fun a b => congrArg Iso.hom (h.triangle_first a b)
  have last : ∀ a b, (α' a b (𝟙_ A)).hom ≫ a ◁ (b ◁ k.hom ≫ (ρ_ b).hom) =
      (a ⊗ b) ◁ k.hom ≫ (ρ_ (a ⊗ b)).hom :=
    fun a b => congrArg Iso.hom (h.triangle_last a b)
  have eα : ∀ a b c, α' a b c = α_ a b c := fun a b c => by
    refine Iso.ext ((hα a b c).trans (twistedAssociator_eq k (fun a b => ?_) (fun a b => ?_) a b c))
    · rw [← hα]
      exact first a b
    · rw [← hα]
      exact last a b
  have hk : k = Iso.refl _ := by
    refine Iso.ext (unitTwist_eq_id k.hom ?_)
    have e := congrArg Iso.hom (h.triangle_middle (𝟙_ A) (𝟙_ A))
    rw [eα] at e
    exact e
  subst hk
  have eβ : ∀ a b, β' a b = β_ a b := fun a b => by
    refine Iso.ext ((hβ a b).trans (twistedBraiding_eq (fun a => ?_) (fun a => ?_) a b))
    · rw [← hβ]
      simpa using congrArg Iso.hom (h.braiding_unit_left a)
    · rw [← hβ]
      simpa using congrArg Iso.hom (h.braiding_unit_right a)
  obtain rfl : α' = fun a b c => α_ a b c := funext fun a => funext fun b => funext (eα a b)
  obtain rfl : β' = fun a b => β_ a b := funext fun a => funext (eβ a)
  have er : (fun a : A => whiskerLeftIso a (Iso.refl (𝟙_ A)) ≪≫ ρ_ a) = fun a => ρ_ a :=
    funext fun a => Iso.ext (by simp)
  rw [er] at h
  exact h

end StripMultiplication

namespace StripCells

open StripMultiplication

variable [BraidedCategory A] [BalancedBraided A] [K.one.Full] [K.one.Faithful]

/-- **Untwisting**: strips with the balanced cells up to coordinates give, after the variables
of the multiplication and the unit are changed by automorphisms, the balanced cells themselves. -/
theorem exists_hasCells_retwist (C : StripCells K) (hA : ∀ a b : A, Nonempty (a ⟶ b)) :
    ∃ (p q : 𝟭 A ≅ 𝟭 A) (k : 𝟙_ A ≅ 𝟙_ A),
      ((⟨C.mul, C.unit⟩ : StripMultiplication K).retwist p q k).HasCells (fun a b c => α_ a b c)
        (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b) fun a => BalancedBraided.twist a := by
  let S₀ : StripMultiplication K := ⟨C.mul, C.unit⟩
  -- the unit laws
  obtain ⟨φL, hφL⟩ := exists_auto_of (isNaturalHom_unitS S₀) (fun x => inferInstance)
    C.unitLeft₀ fun _ => unitLeftMap_comp_planeProj_zero
  obtain ⟨ψL, hψL⟩ := exists_auto_of (isNaturalHom_π (K := K) (0 : Fin 1))
    (fun x => inferInstanceAs (IsIso (Hom.fibre (K.π x (0 : Fin 1)))))
    C.unitLeft₁ fun _ => unitLeftMap_comp_planeProj_one
  obtain ⟨ψR, hψR⟩ := exists_auto_of (isNaturalHom_π (K := K) (0 : Fin 1))
    (fun x => inferInstanceAs (IsIso (Hom.fibre (K.π x (0 : Fin 1)))))
    C.unitRight₀ fun _ => unitRightMap_comp_planeProj_zero
  let gL := autoOfEval ψL
  let gR := autoOfEval ψR
  let cL : 𝟙_ A ≅ 𝟙_ A := φL.app (Fin.cons (𝟙_ A) Fin.elim0)
  let cu := cL ≪≫ (gR.app (𝟙_ A)).symm
  let S := S₀.retwist gR gL cu
  obtain ⟨φR, hφR⟩ := exists_auto_of (isNaturalHom_unitS S) (fun x => inferInstance)
    C.unitRight₁ fun _ => unitRightMap_comp_planeProj_one
  obtain ⟨φl, hφl⟩ := exists_auto_of
    (isNaturalHom_sel_mulS S (firstTwo 1) (firstTwo_injective 1))
    (fun x => isIso_fibre_sel_mulS S _ (firstTwo_injective 1) x) C.left₀ fun x =>
      congrArg Hom.base (K.pairTo_π_zero _ _ _ _ _ : S.leftS x ≫ K.π _ 0 = _)
  obtain ⟨ψl, hψl⟩ := exists_auto_of (isNaturalHom_π (K := K) (2 : Fin 3))
    (fun x => inferInstanceAs (IsIso (Hom.fibre (K.π x (2 : Fin 3))))) C.left₁ fun x =>
      congrArg Hom.base (K.pairTo_π_one _ _ _ _ _ : S.leftS x ≫ K.π _ 1 = _)
  obtain ⟨φr, hφr⟩ := exists_auto_of
    (isNaturalHom_sel_mulS S Fin.succ (Fin.succ_injective 2))
    (fun x => isIso_fibre_sel_mulS S _ (Fin.succ_injective 2) x) C.right₁ fun x =>
      congrArg Hom.base (K.pairTo_π_one _ _ _ _ _ : S.rightS x ≫ K.π _ 1 = _)
  obtain ⟨ψr, hψr⟩ := exists_auto_of (isNaturalHom_π (K := K) (0 : Fin 3))
    (fun x => inferInstanceAs (IsIso (Hom.fibre (K.π x (0 : Fin 3))))) C.right₀ fun x =>
      congrArg Hom.base (K.pairTo_π_zero _ _ _ _ _ : S.rightS x ≫ K.π _ 0 = _)
  obtain ⟨σ₀, hσ₀⟩ := exists_auto_of (isNaturalHom_π (K := K) (1 : Fin 2))
    (fun x => inferInstanceAs (IsIso (Hom.fibre (K.π x (1 : Fin 2))))) C.swap₀ fun x =>
      swapMap_comp_planeProj 0
  obtain ⟨σ₁, hσ₁⟩ := exists_auto_of (isNaturalHom_π (K := K) (0 : Fin 2))
    (fun x => inferInstanceAs (IsIso (Hom.fibre (K.π x (0 : Fin 2))))) C.swap₁ fun x =>
      swapMap_comp_planeProj 1
  have nmor : ∀ a : A, Nonempty (a ⟶ 𝟙_ A) := fun a => hA a _
  let k : 𝟙_ A ≅ 𝟙_ A := (gL.app (𝟙_ A)).symm ≪≫ φR.app (Fin.cons (𝟙_ A) Fin.elim0)
  -- the isomorphisms do not see the variables that their functors forget
  have hcL : ∀ a, φL.hom.app (Fin.cons a Fin.elim0) = cL.hom := fun a =>
    eq_of_comm_id (φL.hom.naturality (Fin.cases (motive := fun i =>
      (Fin.cons a Fin.elim0 : Fin 1 → A) i ⟶ (Fin.cons (𝟙_ A) Fin.elim0 : Fin 1 → A) i)
      (nmor a).some fun i => i.elim0)) rfl rfl
  have hcR : ∀ a, φR.hom.app (Fin.cons a Fin.elim0) = φR.hom.app (Fin.cons (𝟙_ A) Fin.elim0) :=
    fun a => eq_of_comm_id (φR.hom.naturality (Fin.cases (motive := fun i =>
      (Fin.cons a Fin.elim0 : Fin 1 → A) i ⟶ (Fin.cons (𝟙_ A) Fin.elim0 : Fin 1 → A) i)
      (nmor a).some fun i => i.elim0)) rfl rfl
  have hU : ∀ a b c : A, φl.hom.app (Fin.cons a (pairObj b c)) =
      φl.hom.app (Fin.cons a (pairObj b (𝟙_ A))) := fun a b c =>
    eq_of_comm_id (φl.hom.naturality (tripleHom (𝟙 a) (𝟙 b) (nmor c).some))
      (id_tensorHom_id a b) (id_tensorHom_id a b)
  have hV : ∀ a b c : A, ψl.hom.app (Fin.cons a (pairObj b c)) =
      ψl.hom.app (Fin.cons (𝟙_ A) (pairObj (𝟙_ A) c)) := fun a b c =>
    eq_of_comm_id (ψl.hom.naturality (tripleHom (nmor a).some (nmor b).some (𝟙 c))) rfl rfl
  have hU' : ∀ a b c : A, φr.hom.app (Fin.cons a (pairObj b c)) =
      φr.hom.app (Fin.cons (𝟙_ A) (pairObj b c)) := fun a b c =>
    eq_of_comm_id (φr.hom.naturality (tripleHom (nmor a).some (𝟙 b) (𝟙 c)))
      (id_tensorHom_id b c) (id_tensorHom_id b c)
  have hV' : ∀ a b c : A, ψr.hom.app (Fin.cons a (pairObj b c)) =
      ψr.hom.app (Fin.cons a (pairObj (𝟙_ A) (𝟙_ A))) := fun a b c =>
    eq_of_comm_id (ψr.hom.naturality (tripleHom (𝟙 a) (nmor b).some (nmor c).some)) rfl rfl
  have hs : ∀ a b : A, σ₀.hom.app (pairObj a b) = σ₀.hom.app (pairObj (𝟙_ A) b) := fun a b =>
    eq_of_comm_id (σ₀.hom.naturality (pairHom (nmor a).some (𝟙 b))) rfl rfl
  have ht : ∀ a b : A, σ₁.hom.app (pairObj a b) = σ₁.hom.app (pairObj a (𝟙_ A)) := fun a b =>
    eq_of_comm_id (σ₁.hom.naturality (pairHom (𝟙 a) (nmor b).some)) rfl rfl
  let Φl (a b : A) : a ⊗ b ≅ a ⊗ b :=
    (gR.app (a ⊗ b)).symm ≪≫ φl.app (Fin.cons a (pairObj b (𝟙_ A)))
  let Ψl (c : A) : c ≅ c :=
    (gL.app c).symm ≪≫ ψl.app (Fin.cons (𝟙_ A) (pairObj (𝟙_ A) c))
  let Ψr (a : A) : a ≅ a :=
    (gR.app a).symm ≪≫ ψr.app (Fin.cons a (pairObj (𝟙_ A) (𝟙_ A)))
  let Φr (b c : A) : b ⊗ c ≅ b ⊗ c :=
    (gL.app (b ⊗ c)).symm ≪≫ φr.app (Fin.cons (𝟙_ A) (pairObj b c))
  let Sb (b : A) : b ≅ b := (gR.app b).symm ≪≫ σ₀.app (pairObj (𝟙_ A) b)
  let Ta (a : A) : a ≅ a := (gL.app a).symm ≪≫ σ₁.app (pairObj a (𝟙_ A))
  -- the words of the given cells as words of the new multiplication
  have eL : ∀ a, C.unitLeftHom (Fin.cons a Fin.elim0) ≫ C.mulHom (𝟙_ A) a =
      (S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)) := by
    intro a
    refine (S₀.comp_mulS_eq gR gL cu (φ := gR.hom.app (𝟙_ A)) (ψ := gL.hom.app a)
      (eq_comp_pairHom (K := K) (S.unitLeftS _) _ _ _ ?_ ?_)).trans ?_
    · refine (K.pairTo_π_zero _ _ _ _ _).trans ((hφL _).trans ?_)
      refine Eq.trans ?_ (congrArg (· ≫ _) ((S.unitLeftS_π_zero a).trans
        (S₀.retwist_unitS gR gL cu _))).symm
      refine comp_lift_split _ ?_
      refine Eq.trans ?_ (hcL a).symm
      exact (Category.assoc _ _ _).trans ((congrArg (cL.hom ≫ ·) (gR.app (𝟙_ A)).inv_hom_id).trans
        (Category.comp_id _))
    · exact (K.pairTo_π_one _ _ _ _ _).trans ((hψL _).trans
        (congrArg (· ≫ _) (S.unitLeftS_π_one a).symm))
    · refine (congrArg (fun z => _ ≫ Elements.lift z) ?_).trans
        ((congrArg (_ ≫ ·) (lift_id _)).trans (Category.comp_id _))
      exact (congrArg K.one.map (tensor_inv_hom_self (gR.app (𝟙_ A)) (gL.app a))).trans
        (K.one.map_id _)
  have eR : ∀ a, C.unitRightHom (Fin.cons a Fin.elim0) ≫ C.mulHom a (𝟙_ A) =
      (S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))) ≫
        Elements.lift (K.one.map (a ◁ k.hom)) := by
    intro a
    refine (S₀.comp_mulS_eq gR gL cu (φ := gR.hom.app a)
      (ψ := φR.hom.app (Fin.cons (𝟙_ A) Fin.elim0))
      (eq_comp_pairHom (K := K) (S.unitRightS _) _ _ _ ?_ ?_)).trans ?_
    · exact (K.pairTo_π_zero _ _ _ _ _).trans ((hψR _).trans
        (congrArg (· ≫ _) (S.unitRightS_π_zero a).symm))
    · refine (K.pairTo_π_one _ _ _ _ _).trans ((hφR _).trans ?_)
      exact (congrArg (fun z => S.unitS _ ≫ Elements.lift (K.one.map z)) (hcR a)).trans
        (congrArg (· ≫ _) (S.unitRightS_π_one a).symm)
    · refine congrArg (fun z => _ ≫ Elements.lift (K.one.map z)) ?_
      exact tensor_inv_hom_left (gR.app a) k.hom
  have el : ∀ a b c, C.leftHom (Fin.cons a (pairObj b c)) ≫ C.mulHom (a ⊗ b) c =
      (S.leftS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj (a ⊗ b) c)) ≫
        Elements.lift (K.one.map ((Φl a b).hom ⊗ₘ (Ψl c).hom)) := fun a b c =>
    S₀.comp_mulS_eq gR gL cu (φ := φl.hom.app (Fin.cons a (pairObj b (𝟙_ A))))
      (ψ := ψl.hom.app (Fin.cons (𝟙_ A) (pairObj (𝟙_ A) c)))
      (eq_comp_pairHom (K := K) (S.leftS (Fin.cons a (pairObj b c))) _ _ _
        ((K.pairTo_π_zero _ _ _ _ _).trans ((hφl _).trans
          (congrArg₂ (fun u z => u ≫ Elements.lift (K.one.map z))
            (K.pairTo_π_zero _ _ _ _ _).symm (hU a b c))))
        ((K.pairTo_π_one _ _ _ _ _).trans ((hψl _).trans
          (congrArg₂ (fun u z => u ≫ Elements.lift (K.one.map z))
            (K.pairTo_π_one _ _ _ _ _).symm (hV a b c)))))
  have er : ∀ a b c, C.rightHom (Fin.cons a (pairObj b c)) ≫ C.mulHom a (b ⊗ c) =
      (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c))) ≫
        Elements.lift (K.one.map (Ψr a ⊗ᵢ Φr b c).hom) := fun a b c =>
    S₀.comp_mulS_eq gR gL cu (φ := ψr.hom.app (Fin.cons a (pairObj (𝟙_ A) (𝟙_ A))))
      (ψ := φr.hom.app (Fin.cons (𝟙_ A) (pairObj b c)))
      (eq_comp_pairHom (K := K) (S.rightS (Fin.cons a (pairObj b c))) _ _ _
        ((K.pairTo_π_zero _ _ _ _ _).trans ((hψr _).trans
          (congrArg₂ (fun u z => u ≫ Elements.lift (K.one.map z))
            (K.pairTo_π_zero _ _ _ _ _).symm (hV' a b c))))
        ((K.pairTo_π_one _ _ _ _ _).trans ((hφr _).trans
          (congrArg₂ (fun u z => u ≫ Elements.lift (K.one.map z))
            (K.pairTo_π_one _ _ _ _ _).symm (hU' a b c)))))
  have es : ∀ a b, C.swapHom (pairObj a b) ≫ C.mulHom b a =
      (swapS K a b ≫ S.mulS (pairObj b a)) ≫
        Elements.lift (K.one.map (Sb b ⊗ᵢ Ta a).hom) := fun a b =>
    S₀.comp_mulS_eq gR gL cu (φ := σ₀.hom.app (pairObj (𝟙_ A) b))
      (ψ := σ₁.hom.app (pairObj a (𝟙_ A)))
      (eq_comp_pairHom (K := K) (swapS K a b) _ _ _
        ((K.pairTo_π_zero _ _ _ _ _).trans ((hσ₀ _).trans
          (congrArg₂ (fun u z => u ≫ Elements.lift (K.one.map z))
            (swapS_π_zero K a b).symm (hs a b))))
        ((K.pairTo_π_one _ _ _ _ _).trans ((hσ₁ _).trans
          (congrArg₂ (fun u z => u ≫ Elements.lift (K.one.map z))
            (swapS_π_one K a b).symm (ht a b)))))
  have em : ∀ a b, C.mulHom a b = S.mulS (pairObj a b) ≫
      Elements.lift (K.one.map ((gR.app a).symm ⊗ᵢ (gL.app b).symm).hom) := by
    intro a b
    exact (comp_tensor_cancel (S₀.mulS (pairObj a b)) (gR.app a) (gL.app b)).symm.trans
      (congrArg (· ≫ _) (S₀.retwist_mulS gR gL cu (pairObj a b)).symm)
  refine ⟨gR, gL, cu, HasCells.of_twisted
    (α' := fun a b c => (Φl a b ⊗ᵢ Ψl c) ≪≫ α_ a b c ≪≫ (Ψr a ⊗ᵢ Φr b c).symm)
    (β' := fun a b => ((gR.app a).symm ⊗ᵢ (gL.app b).symm) ≪≫ β_ a b ≪≫ (Sb b ⊗ᵢ Ta a).symm)
    (k := k)
    (X := fun a b => Φl a b ≪≫ whiskerRightIso (Ψr a).symm b)
    (X' := fun b c => whiskerLeftIso b (Ψl c) ≪≫ (Φr b c).symm)
    (V := fun a => (gR.app a).symm ≪≫ (Ta a).symm)
    (U := fun b => (gL.app b).symm ≪≫ (Sb b).symm)
    ⟨fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b g γ hγ => ?_, fun a g γ hγ => ?_⟩
    (fun a b c => ?_) fun a b => ?_⟩
  · refine rowEq_untwist (Φl a b ⊗ᵢ Ψl c) (α_ a b c) (Ψr a ⊗ᵢ Φr b c) ?_
    let x : Fin 3 → A := Fin.cons a (pairObj b c)
    let γ := familyPath (H := fun t => assocIsotopy (σ t))
      (isTame_assocIsotopy.comp_right unitInterval.continuous_symm)
      (a := Hom.base (C.rightHom x ≫ C.mulHom a (b ⊗ c))) (b := (assocIsotopy 0).toHom)
      (by
        rw [unitInterval.symm_zero, ← assocEnd_one]
        exact (congrArg Hom.base (er a b c)).trans
          ((Category.comp_id _).trans (rightS_mulS_base a b c)))
      (by rw [unitInterval.symm_one])
    refine (congrArg₂ RowEq (er a b c) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (el a b c)))).mp ?_
    refine (congrArg (RowEq _) (C.assoc x _ γ fun _ => rfl)).mp ?_
    exact RowEq.of_family (fun t => isAxial_assocIsotopy _)
      (isTame_assocIsotopy.comp_right unitInterval.continuous_symm) γ fun _ => rfl
  · let x : Fin 1 → A := Fin.cons a Fin.elim0
    let γ := familyPath (H := fun t => unitIsotopy .exp t) (isTame_unitIsotopy _)
      (a := Hom.base (K.π x (0 : Fin 1))) (b := (unitIsotopy .exp 1).toHom)
      (by rw [unitIsotopy_zero, PlanesEmbedding.toHom_refl]; exact planeProj_zero) rfl
    refine (congrArg (RowEq _) (((C.unit_left x _ γ fun _ => rfl).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eL a)))))).mp ?_
    exact RowEq.of_family (fun t => isAxial_unitIsotopy _ t) (isTame_unitIsotopy _) γ fun _ => rfl
  · let x : Fin 1 → A := Fin.cons a Fin.elim0
    let γ := familyPath (H := fun t => unitIsotopy .negExp t) (isTame_unitIsotopy _)
      (a := Hom.base (K.π x (0 : Fin 1))) (b := (unitIsotopy .negExp 1).toHom)
      (by rw [unitIsotopy_zero, PlanesEmbedding.toHom_refl]; exact planeProj_zero) rfl
    refine (congrArg (RowEq _) ((C.unit_right x _ γ fun _ => rfl).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (eR a)).trans
        (comp_lift_split _ rfl).symm)))).mp ?_
    exact RowEq.of_family (fun t => isAxial_unitIsotopy _ t) (isTame_unitIsotopy _) γ fun _ => rfl
  · let γ' := (pathPostcomp hC γ (𝟙 _) rfl rfl).cast (congrArg Hom.base (es a b)) rfl
    have e : Elements.move (swapS K a b ≫ S.mulS (pairObj b a)) γ ≫
        Elements.lift (K.one.map (Sb b ⊗ᵢ Ta a).hom) =
        C.mulHom a b ≫ Elements.lift (K.one.map (β_ a b).hom) :=
      (move_comp _ _ γ).trans ((move_ext (es a b).symm _ γ' fun _ => rfl).trans
        (C.braiding a b _ γ' fun t => (Category.comp_id _).trans (hγ t)))
    exact eq_untwist ((gR.app a).symm ⊗ᵢ (gL.app b).symm) (β_ a b) (Sb b ⊗ᵢ Ta a)
      (e.trans (congrArg (· ≫ _) (em a b)))
  · exact C.twist _ g γ hγ
  · exact tensorIso_associator_eq _ _ _ _
  · exact tensorIso_braiding_eq (gR.app a).symm (Ta a) (gL.app b).symm (Sb b)

end StripCells

end FactorizationHomology.Bridge

end
