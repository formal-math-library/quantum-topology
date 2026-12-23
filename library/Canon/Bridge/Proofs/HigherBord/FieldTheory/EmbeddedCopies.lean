import Canon.Bordism.Unoriented.Monoidal
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.Bordism.Higher.DegenerateArrow
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.LoopedBord
import Canon.Lemmas.FurtherNotions.BordismComparison.SourceFibre

/-!
# Equivalences to embedded copies and the functors that read off fibres and slabs

An equivalence of closed manifolds and bordisms with the homotopy category of a `Γ`-object under
the bordisms in one direction that sends them to their embedded copies determines, on the homotopy
category of the bordisms themselves, a functor that reads off fibres and slabs, as soon as every
object has a fibre and every arrow between distinct midpoints a slab.

## Main definitions

* `HigherBord.IsEquivalenceToEmbeddedCopies`: a symmetric monoidal equivalence that sends closed
  manifolds and bordisms to their embedded copies.

## Main results

* `HigherBord.IsEquivalenceToEmbeddedCopies.factorsThroughFibres`.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherBord

variable {k : ℕ}

/-- For a map `i` into a `Γ`-object `B` from the bordisms cut along one direction, the functor `E`
to the homotopy category of `B` is a symmetric monoidal equivalence for the structure of that
homotopy category and sends closed manifolds and bordisms to their embedded copies. It is needed
for models of a bordism `(∞, 1)`-category, where `HigherBord.IsBordismEquivalence` follows from
it. -/
def IsEquivalenceToEmbeddedCopies (k : ℕ) {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 0)}
    (i : PBordGamma (1 + k) (1 + 0) ⟶ B) {b : (B.obj (0 : ℕ)).Obj}
    (hb : ((i.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
      (PBordGamma.empty (1 + k) (1 + 0) 0) = b)
    (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 B b).obj (1 : ℕ))) : Prop :=
  (∃ h : IsSymmetricMonoidal (loopGamma 0 B b),
      let _ := (hoSymmMonoidal h).1
      let _ := (hoSymmMonoidal h).2
      IsSymmetricMonoidalEquivalence E) ∧
    SendsToEmbeddedCopies k 0 E (hoCat.map ((loopGammaMap 0 i hb).app (1 : ℕ)))

/-- If every object of the bordisms in one direction has a fibre and every arrow between distinct
midpoints a slab, then an equivalence to embedded copies composes with a functor that reads off
fibres and slabs to the functor of homotopy categories under the bordisms. -/
theorem IsEquivalenceToEmbeddedCopies.factorsThroughFibres
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 0)} {i : PBordGamma (1 + k) (1 + 0) ⟶ B}
    {b : (B.obj (0 : ℕ)).Obj}
    {hb : ((i.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
      (PBordGamma.empty (1 + k) (1 + 0) 0) = b}
    {E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 B b).obj (1 : ℕ))}
    (hE : IsEquivalenceToEmbeddedCopies k i hb E)
    (hobj : ∀ x : (LoopedBord k 0).Obj, ∃ (M : Unoriented.BordismB.ClosedManifold k)
      (j : M.carrier → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M j)
    (harr : ∀ (x x' : (LoopedBord k 0).Obj) (a : ((LoopedBord k 0).zeroSlice _⦋1⦌) _⦋0⦌),
      edgeSource _ a = NUpleSimplicialSpace.objZero _ x →
      edgeTarget _ a = NUpleSimplicialSpace.objZero _ x' →
      PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) 0 ≠
          PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) (Fin.last _) →
      ∀ (M N : Unoriented.BordismB.ClosedManifold k) (j : M.carrier → TotalInf (1 + 0) 0)
        (j' : N.carrier → TotalInf (1 + 0) 0),
        PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M j →
        PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x') N j' →
        ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf (1 + 0) 0),
          PBordGamma.IsEmbeddedBordism (LoopedBord.arrowCell a) (Fin.addNat 0 0)
              (PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) 0)
              (PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) (Fin.last _)) W J ∧
            J ∘ W.inEnd = j ∧ J ∘ W.outEnd = j') :
    FactorsThroughFibres k E (hoCat.map ((loopGammaMap 0 i hb).app (1 : ℕ))) := by
  obtain ⟨⟨_, hE, -⟩, η, hη⟩ := hE
  choose M j hj using hobj
  let G := hoCat.map ((loopGammaMap 0 i hb).app (1 : ℕ))
  let e : ∀ z : hoCat (LoopedBord k 0), E.obj (M z.as) ≅ G.obj z :=
    fun z ↦ η (M z.as) z.as (j z.as) (hj z.as)
  let F : hoCat (LoopedBord k 0) ⥤ Unoriented.BordismB.ClosedManifold k :=
    { obj := fun z ↦ M z.as
      map := fun {z z'} g ↦ E.preimage ((e z).hom ≫ G.map g ≫ (e z').inv)
      map_id := fun z ↦ E.map_injective (by simp)
      map_comp := fun g g' ↦ E.map_injective (by simp) }
  have α : F ⋙ E ≅ G := NatIso.ofComponents e fun g ↦ by simp [F, G]
  suffices H : ∀ (x x' : (LoopedBord k 0).Obj) (a : ((LoopedBord k 0).zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource _ a = NUpleSimplicialSpace.objZero _ x)
      (ht : edgeTarget _ a = NUpleSimplicialSpace.objZero _ x'),
      LoopedBord.HasSlabClass a (j x) (j x') (F.map (hoCat.homOfEdge a hs ht)) from
    ⟨F, ⟨j, hj, fun a ↦ H _ _ a _ _⟩, ⟨α⟩⟩
  refine fun x x' a hs ht ↦ ⟨fun hne ↦ ?_, fun he ↦ ?_⟩
  rotate_left
  · obtain ⟨hxx, hf⟩ := LoopedBord.exists_eq_eqToHom_of_midpoint_eq hs ht he
    subst hxx
    exact ⟨(FurtherNotions.BordismComparison.isEmbeddedClosedManifold_arrowCell_iff hs).2 (hj x),
      Diffeomorph.refl _ _ _, rfl, (congrArg F.map hf).trans (eqToHom_map F _)⟩
  obtain ⟨W, J, hW, hin, hout⟩ := harr x x' a hs ht hne _ _ _ _ (hj x) (hj x')
  refine ⟨W, J, hW, hin, hout, E.map_injective ?_⟩
  have key := hη _ _ (Unoriented.BordismB.Hom.mk W) x x' a hs ht (j x) (j x') (hj x) (hj x')
    ⟨fun _ ↦ ⟨W, J, hW, hin, hout, rfl⟩, fun he ↦ absurd he hne⟩
  refine (E.map_preimage _).trans ?_
  rw [← Category.assoc, Iso.comp_inv_eq]
  exact key.symm

end HigherBord
