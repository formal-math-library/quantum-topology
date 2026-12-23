import Canon.Lemmas.ClassicalLanglands.Connection.TensorConnection

/-!
# Connections on a factor and a change of the base

A map `S' ⟶ S` gives a map `X × S' ⟶ X × S`. For a map of modules with connections over it the
difference of the two ways to differentiate is linear over the functions of `X × S`.

## Main results

* `horizontalDefect_smul`: the difference is linear.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  DerivedGeometry

namespace ClassicalLanglands.ConnectionAlongSanity

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X S S' : Over (Spec (CommRingCat.of k))} {b : S' ⟶ S}
  {N : (X ⊗ S).left.Modules} {N' : (X ⊗ S').left.Modules} {U U' : X.left.Opens} {W : S.left.Opens}
  {V V' : (X ⊗ S).left.Opens}

theorem preimage_whisker_le (h : V ≤ (fst X S).left ⁻¹ᵁ U) :
    (X ◁ b).left ⁻¹ᵁ V ≤ (fst X S').left ⁻¹ᵁ U := by
  rw [← whiskerLeft_fst X b]
  exact (X ◁ b).left.preimage_mono h

theorem preimage_whisker_le_snd (h : V ≤ (snd X S).left ⁻¹ᵁ W) :
    (X ◁ b).left ⁻¹ᵁ V ≤ (snd X S').left ⁻¹ᵁ b.left ⁻¹ᵁ W := by
  change _ ≤ (snd X S' ≫ b).left ⁻¹ᵁ W
  rw [← whiskerLeft_snd X b]
  exact (X ◁ b).left.preimage_mono h

/-- Functions of `X` pulled back to `X × S` and then to `X × S'`. -/
theorem whisker_app_fst (h : V ≤ (fst X S).left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    ((X ◁ b).left.app V).hom (pullSection (fst X S) h a) =
      pullSection (fst X S') (preimage_whisker_le h) a := by
  have e : (X ◁ b).left ≫ (fst X S).left = (fst X S').left :=
    congrArg CommaMorphism.left (whiskerLeft_fst X b)
  refine (ConcreteCategory.congr_hom (show (fst X S).left.appLE U V h ≫ (X ◁ b).left.app V = _ by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]) a).trans ?_
  simp only [e]

/-- Functions of `S` pulled back to `X × S` and then to `X × S'`. -/
theorem whisker_app_snd (h : V ≤ (snd X S).left ⁻¹ᵁ W) (r : Γ(S.left, W)) :
    ((X ◁ b).left.app V).hom (pullSection (snd X S) h r) =
      pullSection (snd X S') (preimage_whisker_le_snd h) ((b.left.app W).hom r) := by
  have e : (X ◁ b).left ≫ (snd X S).left = (snd X S').left ≫ b.left :=
    congrArg CommaMorphism.left (whiskerLeft_snd X b)
  refine ConcreteCategory.congr_hom (show (snd X S).left.appLE W V h ≫ (X ◁ b).left.app V =
    b.left.app W ≫ (snd X S').left.appLE _ _ (preimage_whisker_le_snd h) from ?_) r
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  simp only [e]

variable (C : ConnectionAlong (fst X S) (snd X S) N) (C' : ConnectionAlong (fst X S') (snd X S') N')
  (φ : N ⟶ (Scheme.Modules.pushforward (X ◁ b).left).obj N')

/-- The covariant derivatives on the direct image. -/
def directAct (P : vectorFields X U) (V : (X ⊗ S).left.Opens) (h : V ≤ (fst X S).left ⁻¹ᵁ U) :
    Γ((Scheme.Modules.pushforward (X ◁ b).left).obj N', V) →+
      Γ((Scheme.Modules.pushforward (X ◁ b).left).obj N', V) :=
  C'.act (preimage_whisker_le h) P

theorem directAct_fst (P : vectorFields X U) (h : V ≤ (fst X S).left ⁻¹ᵁ U)
    (h' : V ≤ (fst X S).left ⁻¹ᵁ U') (a : Γ(X.left, U'))
    (s : Γ((Scheme.Modules.pushforward (X ◁ b).left).obj N', V)) :
    directAct C' P V h (pullSection (fst X S) h' a • s) =
      pullSection (fst X S) (U := U ⊓ U') (fun _ hz => ⟨h hz, h' hz⟩)
        (vectorFieldApply (restrictVectorField (inf_le_left : U ⊓ U' ≤ U) P)
          (restrictSections X (inf_le_right : U ⊓ U' ≤ U') a)) • s +
        pullSection (fst X S) h' a • directAct C' P V h s := by
  let t : Γ(N', (X ◁ b).left ⁻¹ᵁ V) := s
  let T := Γ((X ⊗ S').left, (X ◁ b).left ⁻¹ᵁ V)
  refine (congrArg (fun x : T => C'.act (preimage_whisker_le h) P (x • t))
    (whisker_app_fst (b := b) h' a)).trans ?_
  refine (connectionAlong_act_pullFst C' (preimage_whisker_le h) (preimage_whisker_le h') a P
    t).trans ?_
  exact congrArg₂ (fun x y : T => x • t + y • C'.act (preimage_whisker_le h) P t)
    (whisker_app_fst (b := b) _ _).symm (whisker_app_fst (b := b) h' a).symm

theorem directAct_snd (P : vectorFields X U) (h : V ≤ (fst X S).left ⁻¹ᵁ U)
    (h' : V ≤ (snd X S).left ⁻¹ᵁ W) (r : Γ(S.left, W))
    (s : Γ((Scheme.Modules.pushforward (X ◁ b).left).obj N', V)) :
    directAct C' P V h (pullSection (snd X S) h' r • s) =
      pullSection (snd X S) h' r • directAct C' P V h s := by
  let t : Γ(N', (X ◁ b).left ⁻¹ᵁ V) := s
  let T := Γ((X ⊗ S').left, (X ◁ b).left ⁻¹ᵁ V)
  refine (congrArg (fun x : T => C'.act (preimage_whisker_le h) P (x • t))
    (whisker_app_snd (b := b) h' r)).trans ?_
  exact (C'.act_const (preimage_whisker_le h) (preimage_whisker_le_snd h') _ P t).trans
    (congrArg (fun x : T => x • C'.act (preimage_whisker_le h) P t)
      (whisker_app_snd (b := b) h' r).symm)

/-- The difference of the two ways to differentiate: it vanishes if the map is horizontal. -/
def horizontalDefect (P : vectorFields X U) (V : (X ⊗ S).left.Opens)
    (h : V ≤ (fst X S).left ⁻¹ᵁ U) :
    Γ(N, V) →+ Γ((Scheme.Modules.pushforward (X ◁ b).left).obj N', V) :=
  (directAct C' P V h).comp (φ.app V).hom - (φ.app V).hom.comp (C.act h P)

theorem horizontalDefect_fst (P : vectorFields X U) (h : V ≤ (fst X S).left ⁻¹ᵁ U)
    (h' : V ≤ (fst X S).left ⁻¹ᵁ U') (a : Γ(X.left, U')) (s : Γ(N, V)) :
    horizontalDefect C C' φ P V h (pullSection (fst X S) h' a • s) =
      pullSection (fst X S) h' a • horizontalDefect C C' φ P V h s :=
  (congrArg₂ (· - ·)
    ((congrArg (directAct C' P V h) (φ.app_smul _ s)).trans (directAct_fst C' P h h' a _))
    ((congrArg (φ.app V).hom (connectionAlong_act_pullFst C h h' a P s)).trans
      ((map_add (φ.app V).hom _ _).trans (congrArg₂ (· + ·) (φ.app_smul _ _)
        (φ.app_smul _ _))))).trans ((add_sub_add_left_eq_sub _ _ _).trans (smul_sub _ _ _).symm)

theorem horizontalDefect_snd (P : vectorFields X U) (h : V ≤ (fst X S).left ⁻¹ᵁ U)
    (h' : V ≤ (snd X S).left ⁻¹ᵁ W) (r : Γ(S.left, W)) (s : Γ(N, V)) :
    horizontalDefect C C' φ P V h (pullSection (snd X S) h' r • s) =
      pullSection (snd X S) h' r • horizontalDefect C C' φ P V h s :=
  (congrArg₂ (· - ·)
    ((congrArg (directAct C' P V h) (φ.app_smul _ s)).trans (directAct_snd C' P h h' r _))
    ((congrArg (φ.app V).hom (C.act_const h h' r P s)).trans (φ.app_smul _ _))).trans
      (smul_sub _ _ _).symm

theorem res_horizontalDefect (P : vectorFields X U) (h : V ≤ (fst X S).left ⁻¹ᵁ U) (i : V' ≤ V)
    (s : Γ(N, V)) : restrictModuleSection _ i (horizontalDefect C C' φ P V h s) =
      horizontalDefect C C' φ P V' (i.trans h) (restrictModuleSection N i s) := by
  have hφ (t : Γ(N, V)) : restrictModuleSection _ i ((φ.app V).hom t) =
      (φ.app V').hom (restrictModuleSection N i t) :=
    (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE i).op) t).symm
  exact (map_sub (restrictModuleSection _ i) _ _).trans (congrArg₂ (· - ·)
    ((C'.act_map (preimage_whisker_le h) ((X ◁ b).left.preimage_mono i) P _).trans
      (congrArg (directAct C' P V' (i.trans h)) (hφ s)))
    ((hφ _).trans (congrArg (φ.app V').hom (C.act_map h i P s))))

open Scheme.Modules in
/-- The difference is linear over the functions. -/
theorem horizontalDefect_smul (P : vectorFields X U) (h : V ≤ (fst X S).left ⁻¹ᵁ U)
    (r : Γ((X ⊗ S).left, V)) (s : Γ(N, V)) :
    horizontalDefect C C' φ P V h (r • s) = r • horizontalDefect C C' φ P V h s := by
  let M := (Scheme.Modules.pushforward (X ◁ b).left).obj N'
  have key := isBalancedFamily_of_pullSection (M₁ := structureModule (X ⊗ S).left) (M₂ := N)
    (N := M) (V₀ := (fst X S).left ⁻¹ᵁ U)
    (F := fun W hW => (smulAddHom Γ((X ⊗ S).left, W) Γ(M, W)).compl₂
      (horizontalDefect C C' φ P W hW))
    (fun {W W'} hW i (f : Γ((X ⊗ S).left, W)) t =>
      (res_smul i f (horizontalDefect C C' φ P W hW t)).trans
        (congrArg (restrictSections _ i f • ·) (res_horizontalDefect C C' φ P hW i t)))
    (fun {U' W} hW h a (f : Γ((X ⊗ S).left, W)) t => Eq.trans
      ((congrArg (· • horizontalDefect C C' φ P W hW t) (mul_comm _ f)).trans (mul_smul f _ _))
      (congrArg (f • ·) (horizontalDefect_fst C C' φ P hW h a t).symm))
    (fun {U' W} hW h a (f : Γ((X ⊗ S).left, W)) t => Eq.trans
      ((congrArg (· • horizontalDefect C C' φ P W hW t) (mul_comm _ f)).trans (mul_smul f _ _))
      (congrArg (f • ·) (horizontalDefect_snd C C' φ P hW h a t).symm))
  have e : (r * 1 : Γ((X ⊗ S).left, V)) • horizontalDefect C C' φ P V h s =
      (1 : Γ((X ⊗ S).left, V)) • horizontalDefect C C' φ P V h (r • s) :=
    key.balanced h r (1 : Γ((X ⊗ S).left, V)) s
  rw [mul_one, one_smul] at e
  exact e.symm

end ClassicalLanglands.ConnectionAlongSanity
