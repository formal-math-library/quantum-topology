/-
The associator of composites of central algebras of families of vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.CentralComposite
import Canon.Lemmas.BraidedDualizability.FamilyDual.PullbackComposite

/-!
# The associator of composites of families

* `FamilyDual.exists_associator_centralComposite`: two composites of three central algebras of
  families bracketed in the two ways are matched by natural, monoidal isomorphisms that respect
  the two balancings and the central functors, when the index maps to the middle factor agree.

The comparisons of the outer actions are written out, so that this file needs no definition
beyond composites.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

section

variable {V : Type*} [Category V] [MonoidalCategory V] [BraidedCategory V]

open BraidedCategory

/-- A unit pair moved past the outer factor of a triple product gives the associator. -/
theorem leftShift_aux (A Y Z : V) :
    ((A ⊗ 𝟙_ V) ⊗ Y) ◁ ((λ_ Z).inv ≫ (λ_ (𝟙_ V)).inv ▷ Z) ≫
      tensorδ (A ⊗ 𝟙_ V) (𝟙_ V ⊗ 𝟙_ V) Y Z ≫
        ((ρ_ A).hom ⊗ₘ (λ_ (𝟙_ V)).hom) ▷ (Y ⊗ Z) = (α_ (A ⊗ 𝟙_ V) Y Z).hom := by
  simp only [tensorδ, braiding_tensor_left_inv, braiding_inv_tensorUnit_left, tensorHom_def]
  monoidal

/-- A unit pair moved past the outer factor on the right gives the inverse associator. -/
theorem rightShift_aux (X Y W : V) :
    ((ρ_ X).inv ≫ X ◁ (λ_ (𝟙_ V)).inv) ▷ (Y ⊗ (𝟙_ V ⊗ W)) ≫
      tensorδ X Y (𝟙_ V ⊗ 𝟙_ V) (𝟙_ V ⊗ W) ≫
        (X ⊗ Y) ◁ ((ρ_ (𝟙_ V)).hom ⊗ₘ (λ_ W).hom) = (α_ X Y (𝟙_ V ⊗ W)).inv := by
  simp only [tensorδ, braiding_tensor_right_inv, braiding_inv_tensorUnit_right, tensorHom_def]
  monoidal

end

attribute [local instance] famPreadditive famLinear endofunctorMonoidalCategory sectLMonoidal
  sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {S₁ S₂ S₃ S₄ K₁ K₂ K₃ J₁₂ J₂₃ J : Type u}
  {a : K₁ → S₁} {b : K₁ → S₂} {c : K₂ → S₂} {d : K₂ → S₃} {e : K₃ → S₃} {g : K₃ → S₄}
  {j₁ : J₁₂ → K₁} {j₂ : J₁₂ → K₂} {m₂ : J₂₃ → K₂} {m₃ : J₂₃ → K₃} {l : J → J₁₂} {r : J → J₂₃}

/-- In one degree, moving a member across the first two factors and then reassociating is
reassociating and then moving it across the first and the product of the other two. -/
theorem move_balancingAt_left {S K : Type u} {c : K → S} (X Z : ModuleCat.{u} k) (t : Fam k S)
    (y : Fam k K) {q q' : K} {s : S} (hp : q = q') (h₁ : s = c q) (h₂ : s = c q') :
    ((move X (y q) (eqToIso (congrArg t h₁))).hom ⊗ₘ 𝟙 Z) ≫
        (balancingAt X (fun q => (t (c q) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ y q) hp Z).hom ≫
          (𝟙 X ⊗ₘ (α_ (t (c q') ⊗ 𝟙_ (ModuleCat.{u} k)) (y q') Z).hom) =
      (balancingAt (X ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ t s)) y hp Z).hom ≫
        (move X (y q' ⊗ Z) (eqToIso (congrArg t h₂))).hom := by
  subst hp h₁
  simp [move, balancingAt]
  monoidal

/-- In one degree, reassociating and then moving a member across the last two factors is moving
it across the product of the first two and the last and then reassociating. -/
theorem move_balancingAt_right {S K : Type u} {d : K → S} (X Z : ModuleCat.{u} k) (t : Fam k S)
    (y : Fam k K) {q q' : K} {s : S} (hp : q = q') (h₁ : d q = s) (h₂ : d q' = s) :
    ((α_ X (y q) (𝟙_ (ModuleCat.{u} k) ⊗ t (d q))).inv ⊗ₘ 𝟙 Z) ≫
        (move (X ⊗ y q) Z (eqToIso (congrArg t h₁))).hom ≫
          (balancingAt X y hp ((t s ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ Z)).hom =
      (balancingAt X (fun q => y q ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ t (d q))) hp Z).hom ≫
        (𝟙 X ⊗ₘ (move (y q') Z (eqToIso (congrArg t h₂))).hom) := by
  subst hp h₁
  simp [move, balancingAt]

/-- Composites of three central algebras of families bracketed in the two ways are matched by
associators when the two index maps to the middle factor agree. -/
theorem exists_associator_centralComposite
    (h₁₂ : ∀ i, b (j₁ i) = c (j₂ i)) (hU₁₂) (h₂₃ : ∀ i, d (m₂ i) = e (m₃ i)) (hU₂₃)
    (hL : ∀ i, (d ∘ j₂) (l i) = e ((m₃ ∘ r) i)) (hUL)
    (hR : ∀ i, b ((j₁ ∘ l) i) = (c ∘ m₂) (r i)) (hUR)
    (hm : ∀ i, j₂ (l i) = m₂ (r i)) :
    let F := famAlg (k := k) a b
    let G := famAlg (k := k) c d
    let H := famAlg (k := k) e g
    letI := F.monoidal
    letI := G.monoidal
    letI := H.monoidal
    letI := F.rightAction
    letI := G.leftAction
    letI := G.rightAction
    letI := H.leftAction
    letI := (famAlg (k := k) (a ∘ j₁) (d ∘ j₂)).rightAction
    letI := (famAlg (k := k) (c ∘ m₂) (g ∘ m₃)).leftAction
    let c₁₂ := centralCompositeOfUniversal (k := k) a b c d j₁ j₂ h₁₂ hU₁₂
    let cL := centralCompositeOfUniversal (k := k) (a ∘ j₁) (d ∘ j₂) e g l (m₃ ∘ r) hL hUL
    let c₂₃ := centralCompositeOfUniversal (k := k) c d e g m₂ m₃ h₂₃ hU₂₃
    let cR := centralCompositeOfUniversal (k := k) a b (c ∘ m₂) (g ∘ m₃) (j₁ ∘ l) r hR hUR
    letI := c₁₂.monoidal
    letI := cL.monoidal
    letI := c₂₃.monoidal
    letI := cR.monoidal
    ∃ φ : ∀ (f : F.carrier) (g : G.carrier) (h : H.carrier),
        (cL.balanced.functor.obj ((c₁₂.balanced.functor.obj f).obj g)).obj h ≅
          (cR.balanced.functor.obj f).obj ((c₂₃.balanced.functor.obj g).obj h),
      (∀ {f f' : F.carrier} {g g' : G.carrier} {h h' : H.carrier} (u : f ⟶ f') (v : g ⟶ g')
          (w : h ⟶ h'),
        (cL.balanced.functor.map ((c₁₂.balanced.functor.map u).app g ≫
              (c₁₂.balanced.functor.obj f').map v)).app h ≫
            (cL.balanced.functor.obj ((c₁₂.balanced.functor.obj f').obj g')).map w ≫
              (φ f' g' h').hom =
          (φ f g h).hom ≫
            (cR.balanced.functor.map u).app ((c₂₃.balanced.functor.obj g).obj h) ≫
              (cR.balanced.functor.obj f').map ((c₂₃.balanced.functor.map v).app h ≫
                (c₂₃.balanced.functor.obj g').map w)) ∧
      (∀ (f f' : F.carrier) (g g' : G.carrier) (h h' : H.carrier),
        μ (Functor.uncurry.obj cL.balanced.functor) ((c₁₂.balanced.functor.obj f).obj g, h)
              ((c₁₂.balanced.functor.obj f').obj g', h') ≫
            (Functor.uncurry.obj cL.balanced.functor).map
                (Prod.mkHom (μ (Functor.uncurry.obj c₁₂.balanced.functor) (f, g) (f', g'))
                  (𝟙 (h ⊗ h'))) ≫
              (φ (f ⊗ f') (g ⊗ g') (h ⊗ h')).hom =
          ((φ f g h).hom ⊗ₘ (φ f' g' h').hom) ≫
            μ (Functor.uncurry.obj cR.balanced.functor) (f, (c₂₃.balanced.functor.obj g).obj h)
                (f', (c₂₃.balanced.functor.obj g').obj h') ≫
              (Functor.uncurry.obj cR.balanced.functor).map
                (Prod.mkHom (𝟙 (f ⊗ f'))
                  (μ (Functor.uncurry.obj c₂₃.balanced.functor) (g, h) (g', h')))) ∧
      (ε (Functor.uncurry.obj cL.balanced.functor) ≫
            (cL.balanced.functor.map (ε (Functor.uncurry.obj c₁₂.balanced.functor))).app
                (𝟙_ H.carrier) ≫
              (φ (𝟙_ F.carrier) (𝟙_ G.carrier) (𝟙_ H.carrier)).hom =
        ε (Functor.uncurry.obj cR.balanced.functor) ≫
          (cR.balanced.functor.obj (𝟙_ F.carrier)).map
            (ε (Functor.uncurry.obj c₂₃.balanced.functor))) ∧
      (∀ (f : F.carrier) (a' : (famBr k S₂).carrier) (g : G.carrier) (h : H.carrier),
        (cL.balanced.functor.map (c₁₂.balanced.balancing f a' g).hom).app h ≫
            (φ f (a' ⊙ₗ g) h).hom ≫
              (cR.balanced.functor.obj f).map
                ((c₂₃.balanced.functor.obj (a' ⊙ₗ g)).map ((λ_ h).inv ≫ (ε H.functor).f ▷ h) ≫
                  δ (Functor.uncurry.obj c₂₃.balanced.functor)
                      ((G.left.obj a').1, (H.right.obj (𝟙_ (Fam k S₄))).1) (g, h) ≫
                    c₂₃.centralIso.hom.app (a', 𝟙_ (Fam k S₄)) ▷
                      (c₂₃.balanced.functor.obj g).obj h) =
          (φ (f ⊙ᵣ a') g h).hom ≫
            (cR.balanced.balancing f a' ((c₂₃.balanced.functor.obj g).obj h)).hom) ∧
      (∀ (f : F.carrier) (g : G.carrier) (a' : (famBr k S₃).carrier) (h : H.carrier),
        (cL.balanced.functor.map
              ((c₁₂.balanced.functor.map ((ρ_ f).inv ≫ f ◁ (ε F.functor).f)).app (g ⊙ᵣ a') ≫
                δ (Functor.uncurry.obj c₁₂.balanced.functor) (f, g)
                    ((F.left.obj (𝟙_ (Fam k S₁))).1, (G.right.obj a').1) ≫
                  (c₁₂.balanced.functor.obj f).obj g ◁
                    c₁₂.centralIso.hom.app (𝟙_ (Fam k S₁), a'))).app h ≫
            (cL.balanced.balancing ((c₁₂.balanced.functor.obj f).obj g) a' h).hom ≫
              (φ f g (a' ⊙ₗ h)).hom =
          (φ f (g ⊙ᵣ a') h).hom ≫
            (cR.balanced.functor.obj f).map (c₂₃.balanced.balancing g a' h).hom) ∧
      ∀ p : (famBr k S₁).carrier × (famBr k S₄).bop.carrier,
        (cL.balanced.functor.map ((c₁₂.balanced.functor.obj (F.left.obj p.1).1).map
                (ε G.functor).f ≫ c₁₂.centralIso.hom.app (p.1, 𝟙_ (Fam k S₃)))).app
              (H.right.obj p.2).1 ≫
            cL.centralIso.hom.app p =
          (φ (F.left.obj p.1).1 (𝟙_ G.carrier) (H.right.obj p.2).1).hom ≫
            (cR.balanced.functor.obj (F.left.obj p.1).1).map
                ((c₂₃.balanced.functor.map (ε G.functor).f).app (H.right.obj p.2).1 ≫
                  c₂₃.centralIso.hom.app (𝟙_ (Fam k S₂), p.2)) ≫
              cR.centralIso.hom.app p := by
  intro F G H c₁₂ cL c₂₃ cR
  refine ⟨fun x y z => isoMk fun i =>
      balancingAt (x (j₁ (l i))) y (hm i) (z (m₃ (r i))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x x' y y' z z' u v w
    funext i
    change (((u (j₁ (l i)) ⊗ₘ 𝟙 (y (j₂ (l i)))) ≫ (𝟙 (x' (j₁ (l i))) ⊗ₘ v (j₂ (l i)))) ⊗ₘ
          𝟙 (z (m₃ (r i)))) ≫
        (𝟙 (x' (j₁ (l i)) ⊗ y' (j₂ (l i))) ⊗ₘ w (m₃ (r i))) ≫
          (balancingAt (x' (j₁ (l i))) y' (hm i) (z' (m₃ (r i)))).hom =
      (balancingAt (x (j₁ (l i))) y (hm i) (z (m₃ (r i)))).hom ≫
        (u (j₁ (l i)) ⊗ₘ 𝟙 (y (m₂ (r i)) ⊗ z (m₃ (r i)))) ≫
          (𝟙 (x' (j₁ (l i))) ⊗ₘ
            ((v (m₂ (r i)) ⊗ₘ 𝟙 (z (m₃ (r i)))) ≫ (𝟙 (y' (m₂ (r i))) ⊗ₘ w (m₃ (r i)))))
    generalize hm i = hp
    generalize m₂ (r i) = t at hp
    subst hp
    simp [balancingAt]
  · intro x x' y y' z z'
    funext i
    change tensorμ _ _ _ _ ≫
        ((tensorμ (x (j₁ (l i))) (y (j₂ (l i))) (x' (j₁ (l i))) (y' (j₂ (l i))) ⊗ₘ 𝟙 _) ≫
            (𝟙 _ ⊗ₘ 𝟙 _)) ≫
          (balancingAt ((x ⊗ x') (j₁ (l i))) (y ⊗ y') (hm i) ((z ⊗ z') (m₃ (r i)))).hom =
      ((balancingAt (x (j₁ (l i))) y (hm i) (z (m₃ (r i)))).hom ⊗ₘ
          (balancingAt (x' (j₁ (l i))) y' (hm i) (z' (m₃ (r i)))).hom) ≫
        tensorμ _ _ _ _ ≫
          ((𝟙 _ ⊗ₘ 𝟙 _) ≫
            (𝟙 _ ⊗ₘ tensorμ (y (m₂ (r i))) (z (m₃ (r i))) (y' (m₂ (r i))) (z' (m₃ (r i)))))
    generalize hm i = hp
    generalize m₂ (r i) = t at hp
    subst hp
    have h := associator_monoidal (x (j₁ (l i))) (y (j₂ (l i)))
      (z (m₃ (r i))) (x' (j₁ (l i))) (y' (j₂ (l i))) (z' (m₃ (r i)))
    simp [balancingAt]
    simp at h
    refine Eq.trans ?_ h
    erw [Category.assoc, Category.assoc]
  · funext i
    change (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫
        ((λ_ (𝟙_ (ModuleCat.{u} k))).inv ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫
          (balancingAt (𝟙_ (ModuleCat.{u} k)) (𝟙_ (Fam k K₂)) (hm i) (𝟙_ (ModuleCat.{u} k))).hom =
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫
        (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
    generalize hm i = hp
    generalize m₂ (r i) = t at hp
    subst hp
    simp [balancingAt]
    monoidal
  · intro x t y z
    funext i
    have h₁ := h₁₂ (l i)
    have h₂ : b (j₁ (l i)) = c (m₂ (r i)) := hR i
    change ((move (x (j₁ (l i))) (y (j₂ (l i))) (eqToIso (congrArg t h₁))).hom ⊗ₘ
          𝟙 (z (m₃ (r i)))) ≫
        (balancingAt (x (j₁ (l i)))
            (fun q => (t (c q) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ y q) (hm i) (z (m₃ (r i)))).hom ≫
          (𝟙 (x (j₁ (l i))) ⊗ₘ
            ((𝟙 ((t (c (m₂ (r i))) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ y (m₂ (r i))) ⊗ₘ
              ((λ_ (z (m₃ (r i)))).inv ≫ (λ_ (𝟙_ (ModuleCat.{u} k))).inv ▷ z (m₃ (r i)))) ≫
            tensorδ (t (c (m₂ (r i))) ⊗ 𝟙_ (ModuleCat.{u} k))
                (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k)) (y (m₂ (r i))) (z (m₃ (r i))) ≫
              ((ρ_ (t (c (m₂ (r i))))).hom ⊗ₘ (λ_ (𝟙_ (ModuleCat.{u} k))).hom) ▷
                (y (m₂ (r i)) ⊗ z (m₃ (r i))))) =
      (balancingAt (x (j₁ (l i)) ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ t (b (j₁ (l i))))) y (hm i)
          (z (m₃ (r i)))).hom ≫
        (move (x (j₁ (l i))) (y (m₂ (r i)) ⊗ z (m₃ (r i))) (eqToIso (congrArg t h₂))).hom
    rw [id_tensorHom ((t (c (m₂ (r i))) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ y (m₂ (r i))),
      leftShift_aux]
    exact move_balancingAt_left _ _ t y (hm i) h₁ h₂
  · intro x y t z
    funext i
    have h₁ : d (j₂ (l i)) = e (m₃ (r i)) := hL i
    have h₂ := h₂₃ (r i)
    change (((((ρ_ (x (j₁ (l i)))).inv ≫
              x (j₁ (l i)) ◁ (λ_ (𝟙_ (ModuleCat.{u} k))).inv) ⊗ₘ
            𝟙 (y (j₂ (l i)) ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ t (d (j₂ (l i)))))) ≫
          tensorδ (x (j₁ (l i))) (y (j₂ (l i))) (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k))
              (𝟙_ (ModuleCat.{u} k) ⊗ t (d (j₂ (l i)))) ≫
            (x (j₁ (l i)) ⊗ y (j₂ (l i))) ◁
              ((ρ_ (𝟙_ (ModuleCat.{u} k))).hom ⊗ₘ (λ_ (t (d (j₂ (l i))))).hom)) ⊗ₘ
              𝟙 (z (m₃ (r i)))) ≫
        (move (x (j₁ (l i)) ⊗ y (j₂ (l i))) (z (m₃ (r i))) (eqToIso (congrArg t h₁))).hom ≫
          (balancingAt (x (j₁ (l i))) y (hm i)
            ((t (e (m₃ (r i))) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ z (m₃ (r i)))).hom =
      (balancingAt (x (j₁ (l i))) (fun q => y q ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ t (d q))) (hm i)
          (z (m₃ (r i)))).hom ≫
        (𝟙 (x (j₁ (l i))) ⊗ₘ
          (move (y (m₂ (r i))) (z (m₃ (r i))) (eqToIso (congrArg t h₂))).hom)
    rw [tensorHom_id _ (y (j₂ (l i)) ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ t (d (j₂ (l i))))),
      rightShift_aux]
    exact move_balancingAt_right _ _ t y (hm i) h₁ h₂
  · intro p
    funext i
    change (((𝟙 (p.1 (a (j₁ (l i))) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ₘ
            (λ_ (𝟙_ (ModuleCat.{u} k))).inv) ≫
          ((ρ_ (p.1 (a (j₁ (l i))))).hom ⊗ₘ (λ_ (𝟙_ (ModuleCat.{u} k))).hom)) ⊗ₘ
            𝟙 (𝟙_ (ModuleCat.{u} k) ⊗ p.2 (g (m₃ (r i))))) ≫
        ((ρ_ (p.1 (a (j₁ (l i))))).hom ⊗ₘ (λ_ (p.2 (g (m₃ (r i))))).hom) =
      (balancingAt (p.1 (a (j₁ (l i))) ⊗ 𝟙_ (ModuleCat.{u} k)) (𝟙_ (Fam k K₂)) (hm i)
          (𝟙_ (ModuleCat.{u} k) ⊗ p.2 (g (m₃ (r i))))).hom ≫
        (𝟙 (p.1 (a (j₁ (l i))) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ₘ
            (((λ_ (𝟙_ (ModuleCat.{u} k))).inv ⊗ₘ
                𝟙 (𝟙_ (ModuleCat.{u} k) ⊗ p.2 (g (m₃ (r i))))) ≫
              ((ρ_ (𝟙_ (ModuleCat.{u} k))).hom ⊗ₘ (λ_ (p.2 (g (m₃ (r i))))).hom))) ≫
          ((ρ_ (p.1 (a (j₁ (l i))))).hom ⊗ₘ (λ_ (p.2 (g (m₃ (r i))))).hom)
    generalize hm i = hp
    generalize m₂ (r i) = q at hp
    subst hp
    simp only [balancingAt, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso_refl,
      Iso.refl_hom, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    monoidal

end BraidedDualizability.FamilyDual
