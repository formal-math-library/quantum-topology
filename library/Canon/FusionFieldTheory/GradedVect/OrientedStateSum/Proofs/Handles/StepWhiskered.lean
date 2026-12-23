/-
The morphism of a step as a whiskered bimodule transformation.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepMorphism
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepReading

/-!
# A step as a whiskered middle part

Two cut cells with one common side, whose outer sides are joined to degenerate edges, have as
long side, read in bimodule functors, the transformation of the middle part whiskered by the
bimodule functors of the two outer parts.

## Main results

* `FusionFieldTheory.Handles.exists_stepWhiskered`: **the step is its middle part whiskered.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k}
  {M N N' Q : FinBimodCat k C D} {W : NUpleSimplicialSpace.{0} 2}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W)
  {F G G' H : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌} {g' : G' ⟶ W.curry _⦋0⦌}
  {h : H ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  {b' : (Functor.const _).obj Δ[0] ⟶ G'} {c : (Functor.const _).obj Δ[0] ⟶ H}
  (ha : a ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one N) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hb' : b' ≫ g' = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one N') ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hc : c ≫ h = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one Q) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (kW : ∀ K, SSet.KanComplex (W.obj K)) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
  (kG : ∀ K, SSet.KanComplex (G.obj K)) (cG : ∀ K, IsWeakEquivalence (toUnit (G.obj K)))
  (kG' : ∀ K, SSet.KanComplex (G'.obj K)) (cG' : ∀ K, IsWeakEquivalence (toUnit (G'.obj K)))
  (kH : ∀ K, SSet.KanComplex (H.obj K)) (cH : ∀ K, IsWeakEquivalence (toUnit (H.obj K)))

include kW hΦ kF cF kG cG kG' cG' kH cH in
/-- **The step is its middle part whiskered.** The long side of two cut cells with one common side
is read as the middle transformation whiskered by the readings of the two outer parts. -/
theorem exists_stepWhiskered (t : ((legsComp f g h).obj (op intervalIndex)) _⦋0⦌)
    (t' : ((legsComp g g' h).obj (op intervalIndex)) _⦋0⦌)
    (hm : ((legsSecond f g h).app (op intervalIndex)).app (op ⦋0⦌) t =
      ((legsComposite g g' h).app (op intervalIndex)).app (op ⦋0⦌) t')
    (hfirst : ∃ γ : Δ[1] ⟶ (legsHom f g).zeroSlice _⦋1⦌,
      intervalVertex 0 ≫ γ =
        SSet.const (((legsFirst f g h).app (op intervalIndex)).app (op ⦋0⦌) t) ∧
      ∃ o, intervalVertex 1 ≫ γ = SSet.const (((legsHom f g).zeroSlice.σ 0).app (op ⦋0⦌) o))
    (hsecond : ∃ γ : Δ[1] ⟶ (legsHom g' h).zeroSlice _⦋1⦌,
      intervalVertex 0 ≫ γ =
        SSet.const (((legsSecond g g' h).app (op intervalIndex)).app (op ⦋0⦌) t') ∧
      ∃ o, intervalVertex 1 ≫ γ = SSet.const (((legsHom g' h).zeroSlice.σ 0).app (op ⦋0⦌) o)) :
    ∃ (x x' : (legsComp f g h).Obj) (y y' : (legsComp g g' h).Obj)
      (hx : edgeSource (legsComp f g h).zeroSlice t = (legsComp f g h).objZero x)
      (hx' : edgeTarget (legsComp f g h).zeroSlice t = (legsComp f g h).objZero x')
      (hy : edgeSource (legsComp g g' h).zeroSlice t' = (legsComp g g' h).objZero y)
      (hy' : edgeTarget (legsComp g g' h).zeroSlice t' = (legsComp g g' h).objZero y')
      (p : M ⟶ N) (d d' : N ⟶ N') (q : N' ⟶ Q)
      (j : (legsLabel P Φ hb hb').obj d ≅ (hoCat.map (legsFirst g g' h)).obj (hoCat.mk y))
      (j' : (legsLabel P Φ hb hb').obj d' ≅ (hoCat.map (legsFirst g g' h)).obj (hoCat.mk y'))
      (θ : d ⟶ d')
      (e : (legsLabel P Φ ha hc).obj (p ≫ d ≫ q) ≅
        (hoCat.map (legsComposite f g h)).obj (hoCat.mk x))
      (e' : (legsLabel P Φ ha hc).obj (p ≫ d' ≫ q) ≅
        (hoCat.map (legsComposite f g h)).obj (hoCat.mk x')),
      (legsLabel P Φ hb hb').map θ ≫ j'.hom =
        j.hom ≫ (hoCat.map (legsFirst g g' h)).map (hoCat.homOfEdge t' hy hy') ∧
      (legsLabel P Φ ha hc).map (p ◁ θ ▷ q) ≫ e'.hom =
        e.hom ≫ (hoCat.map (legsComposite f g h)).map (hoCat.homOfEdge t hx hx') := by
  obtain ⟨x, x', y, y', hx, hx', hy, hy', ε, ε', i₁, i₃, hε⟩ :=
    exists_edgeMorphisms (legsFirst f g h) (legsSecond f g h) (legsComposite g g' h)
      (legsSecond g g' h) t t' hm hfirst hsecond
  obtain ⟨E, hE⟩ := exists_slabReading P Φ ha hb hb' hc kW hΦ kF cF kG cG kG' cG' kH cH
  have := isEquivalence_legsLabel P Φ ha hb kW hΦ kF cF kG cG
  have := isEquivalence_legsLabel P Φ hb hb' kW hΦ kG cG kG' cG'
  have := isEquivalence_legsLabel P Φ hb' hc kW hΦ kG' cG' kH cH
  let i := (legsLabel P Φ ha hb).objObjPreimageIso ((hoCat.map (legsFirst f g h)).obj (hoCat.mk x))
  let j := (legsLabel P Φ hb hb').objObjPreimageIso
    ((hoCat.map (legsFirst g g' h)).obj (hoCat.mk y))
  let j' := (legsLabel P Φ hb hb').objObjPreimageIso
    ((hoCat.map (legsFirst g g' h)).obj (hoCat.mk y'))
  let l := (legsLabel P Φ hb' hc).objObjPreimageIso
    ((hoCat.map (legsSecond g g' h)).obj (hoCat.mk y))
  obtain ⟨θ, hθ⟩ := (legsLabel P Φ hb hb').map_surjective
    (j.hom ≫ (hoCat.map (legsFirst g g' h)).map (hoCat.homOfEdge t' hy hy') ≫ j'.inv)
  have hj : (legsLabel P Φ hb hb').map θ ≫ j'.hom =
      j.hom ≫ (hoCat.map (legsFirst g g' h)).map (hoCat.homOfEdge t' hy hy') := by simp [hθ]
  let i' := i ≪≫ @asIso _ _ _ _ _ i₁
  let l' := l ≪≫ @asIso _ _ _ _ _ i₃
  exact ⟨x, x', y, y', hx, hx', hy, hy', _, _, _, _, j, j', θ,
    E (hoCat.mk x) (hoCat.mk y) ε _ _ _ i j l, E (hoCat.mk x') (hoCat.mk y') ε' _ _ _ i' j' l', hj,
    hE _ _ ε ε' i i' j j' l l' θ hε rfl hj rfl⟩

end FusionFieldTheory.Handles
