/-
The endomorphisms of an arrow inside those of a corner of a composite.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CornerFunctor
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CornerLift

/-!
# Endomorphisms in a corner of a composite

Let `f : u ⟶ x` have a right adjoint, let a cut unit `η ≫ e ▷ k'` of `k : x ⟶ s` be an exact
inclusion of the identity, and let `W` split the whiskering of `e` by `f`. Whiskering by `k`
followed by compression to `W` is a fully faithful functor from the endomorphisms of `f` to those
of `W`, where one-sided inverses of 3-morphisms between arrows out of `u` are two-sided.

* `HigherFusion.exists_endCorner`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u x s : X.Obj}

/-- Transpositions exist. -/
theorem exists_isTransposition {u z : X.Obj} {f : (X.homSpace u z).Obj}
    {g : (X.homSpace z u).Obj} (adj : Bicategory.Adjunction ((arrowHom hX u z).obj (hoCat.mk f))
      ((arrowHom hX z u).obj (hoCat.mk g)))
    (i : (arrowHom hX u u).obj (hoCat.mk (X.idHom u)) ≅ 𝟙 _) (o : (X.homSpace u z).Obj) :
    ∃ (m : (X.homSpace u u).Obj) (ψ : (arrowHom hX u u).obj (hoCat.mk m) ≅
        (arrowHom hX u z).obj (hoCat.mk o) ≫ (arrowHom hX z u).obj (hoCat.mk g))
      (Q : hoCat ((X.homSpace u u).homSpace (X.idHom u) m) ⥤
        hoCat ((X.homSpace u z).homSpace f o)), Q.IsEquivalence ∧ IsTransposition hX adj i ψ Q :=
  have ⟨m, _, _, _, _, _, _, _, ψ, hQe, hQ⟩ := exists_transpose_classes hX adj i o
  ⟨m, ψ, _, hQe, hQ⟩

/-- **The endomorphisms of `f` in a corner of the composite with `k`.** -/
theorem exists_endCorner {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g)))
    {k : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX s}
    {k' : markedObj (n := n + 1) hX s ⟶ markedObj (n := n + 1) hX x}
    (adjk : Bicategory.Adjunction k k') (e : k ⟶ k) (σ' : k ≫ k' ⟶ 𝟙 _)
    (hσ : (adjk.unit ≫ e ▷ k') ≫ σ' = 𝟙 _)
    (hσ' : ReadsIdRetract hX (σ' ≫ adjk.unit ≫ e ▷ k'))
    {w W : (X.homSpace u s).Obj}
    (J : (arrowHom hX u x).obj (hoCat.mk f) ≫ k ≅ (arrowHom hX u s).obj (hoCat.mk w))
    (inc : hoCat.mk W ⟶ hoCat.mk w) (prj : hoCat.mk w ⟶ hoCat.mk W) (hip : inc ≫ prj = 𝟙 _)
    (hpi : IsIdRetractClass (prj ≫ inc))
    (he : (arrowHom hX u s).map (prj ≫ inc) = J.inv ≫ _ ◁ e ≫ J.hom)
    (hfin : ∀ {z : X.Obj} {l l' : (X.homSpace u z).Obj}
      (v : hoCat ((X.homSpace u z).homSpace l l')) (p q : v ⟶ v), p ≫ q = 𝟙 v → q ≫ p = 𝟙 v) :
    ∃ G : hoCat ((X.homSpace u x).homSpace f f) ⥤ hoCat ((X.homSpace u s).homSpace W W),
      G.Full ∧ G.Faithful ∧ ∀ t, (arrowHom hX u s).map (hoCat.homMk (G.obj t).as) =
        (arrowHom hX u s).map inc ≫ (J.inv ≫ (arrowHom hX u x).map (hoCat.homMk t.as) ▷ k ≫
          J.hom) ≫ (arrowHom hX u s).map prj := by
  have hS := isCompleteNFoldSegal_homSpace hX u s
  let F := arrowHom hX u s
  obtain ⟨i⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX u
  obtain ⟨w', ⟨J'⟩⟩ := exists_arrowHom_iso hX (k' ≫ (arrowHom hX x u).obj (hoCat.mk g))
  have hU := isCompleteNFoldSegal_homSpace hX u u
  obtain ⟨m, ψ, Q, _, hQ⟩ := exists_isTransposition hX adj i f
  obtain ⟨m', ψ', Q', _, hQ'⟩ := exists_isTransposition hX
    (Canon.BicatAdjunction.ofIsoRight (Canon.BicatAdjunction.ofIsoLeft (adj.comp adjk) J) J') i w
  obtain ⟨l, _, _, hl⟩ := exists_cornerFunctor hX adj adjk e σ' hσ hσ' J J' i ψ ψ' Q hQ Q' hQ'
    (fun v => hfin v)
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hS.1.isSegalSpace_zeroSlice inc
  obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hS.1.isSegalSpace_zeroSlice prj
  have hee := congrArg F.map (hpi.comp_self hS)
  rw [Functor.map_comp _ (hoCat.homMk b ≫ hoCat.homMk a), he] at hee
  simp only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi] at hee
  rw [← Category.assoc, cancel_mono] at hee
  obtain ⟨G, hG, hG', hc, -⟩ := exists_cornerLift hS (hoCat.mk a) (hoCat.mk b) hip hpi
    (fun v => hfin v) (fun v => hfin v) (Q.inv ⋙ compRight hU _ l ⋙ Q') fun t =>
      F.map_injective (by
        change F.map ((hoCat.homMk b ≫ hoCat.homMk a) ≫ _ ≫ (hoCat.homMk b ≫ hoCat.homMk a)) = _
        refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) he ((Functor.map_comp _ _ _).trans
          (congrArg₂ (· ≫ ·) (hl t) he)))).trans (Eq.trans ?_ (hl t).symm)
        simp [← Bicategory.whisker_exchange_assoc, reassoc_of% hee])
  refine ⟨G, hG, hG', fun t => ?_⟩
  rw [hc, Functor.map_comp, Functor.map_comp, hl]
  have hi : F.map (hoCat.homMk a) ≫ J.inv ≫ _ ◁ e ≫ J.hom = F.map (hoCat.homMk a) := by
    rw [← he, ← Functor.map_comp, ← Category.assoc, hip, Category.id_comp]
  rw [← Bicategory.whisker_exchange]
  simp only [Category.assoc]
  conv_rhs => rw [← hi]
  simp
  rfl

end HigherFusion

end
