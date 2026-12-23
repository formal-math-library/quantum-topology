/-
The Fox colourings of a diagram count the dihedral colourings of the link.
-/
import Canon.Knot.FoxColouring
import Canon.Lemmas.Braid.ClosedBraidEmptyWord
import Canon.Lemmas.Knot.HomCountColourings
import Canon.Lemmas.Knot.MeridianReflection

/-!
# Fox colourings of a diagram and dihedral colourings of the link

A colouring of a link modulo `p` is a homomorphism from the group of the link to the dihedral
group of order `2p` that takes each meridian to a reflection.  The definition
`Diagram.PD.FoxColouring` colours the arcs of a diagram instead.  The two notions give the same
number: a link with a diagram `P` has `P.numFoxColourings p` colourings.

## Main statements

* `Checks.FoxColouring.ncard_foxColourings_eq_numFoxColourings`: the agreement, for links of the
  3-sphere with any number of components.
-/

open scoped Manifold

namespace Checks.FoxColouring

open Diagram Knot Metric

variable {m : ℕ}

/-- A link of the 3-sphere with a diagram `P` is isotopic to the image of a closed braid of a
nonempty word, and the closure diagram of the word has as many Fox colourings as `P`, for every
modulus. -/
theorem exists_isClosedBraidFrom_of_isDiagramOfSphere (hm : 0 < m)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n)
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      w ≠ [] ∧ Braid.IsClosedBraidFrom w f L ∧ K.IsotopicB L.toSphere ∧
        ∀ p : ℕ, (Braid.closureDiagram w).numFoxColourings p = P.numFoxColourings p := by
  obtain ⟨L, hKL, hPL⟩ := hP
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, w₀, L₀, -, hL₀, hiso₀⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hn : 0 < n := by
    obtain ⟨f, -⟩ := hL₀
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f ⟨0, hm⟩).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- one more strand and one more crossing: the word is not empty
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1 + 1 - 1), i = Fin.last n := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂, hiso₂⟩ := hL₀.exists_isotopic_stabilised i (by simp [hi]) true
  have hiso : L₂.IsotopicB L := hiso₂.symm.trans (hiso₀.trans h01.symm)
  obtain ⟨f, hf⟩ := hL₂
  refine ⟨n + 1 + 1, _, f, L₂, by simp, hf,
    hKL.trans (Knot.Link.isotopic_toSphere_iff.2 hiso).symm, fun p => ?_⟩
  have hL₂ : Braid.IsClosedBraid _ L₂ := ⟨f, hf⟩
  obtain ⟨D, hD, L', h1, h2⟩ := hL₂.isDiagramOf
  have hd : (Braid.closureDiagram (w₀.map Braid.liftLetter ++ [(i, true)])).IsDiagramOf
      (Braid.closureOrientation _) L := ⟨D, hD, L', hiso.symm.trans h1, h2⟩
  exact (hd.reidemeisterEquivalent hPL).numFoxColourings_eq p

open DihedralGroup in
/-- **The colourings of a link and of its diagrams.**  A link of the 3-sphere with a diagram `P`
has as many colourings modulo `p`, homomorphisms from its group to the dihedral group `D_p` that
take the meridians to reflections, as `P` has Fox colourings modulo `p`. -/
theorem ncard_foxColourings_eq_numFoxColourings (hm : 0 < m) (p : ℕ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (x : K.complement)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    (K.foxColourings p x).ncard = P.numFoxColourings p := by
  obtain ⟨n, w, f, L, hw, hL, hKL, hfox⟩ := exists_isClosedBraidFrom_of_isDiagramOfSphere hm hP
  -- the group of the link, with meridians as generators
  obtain ⟨E, hE⟩ := hKL.exists_mulEquiv_isMeridian
    (fun (c : Fin m) (g : PresentedGroup (Set.range (Braid.artinRelator w))) =>
      ∃ k, (Braid.strandPerm w).SameCycle (f c) k ∧ g = (PresentedGroup.of k)⁻¹)
    (fun x' => by
      obtain ⟨E', hE'⟩ := hL.exists_mulEquiv_presentedGroup_isMeridian hw x'
      refine ⟨E', ?_⟩
      rintro c g ⟨k, hk, rfl⟩
      rw [map_inv]
      exact hE' c k hk) x
  have key : ∀ ρ : FundamentalGroup K.complement x →* DihedralGroup p, K.IsFoxColouring p ρ ↔
      ∀ k, ρ (E (PresentedGroup.of k)) ∈ Set.range (sr : ZMod p → DihedralGroup p) := by
    intro ρ
    have hinv : ∀ k, ρ (E (PresentedGroup.of k)⁻¹) ∈ Set.range (sr : ZMod p → DihedralGroup p) ↔
        ρ (E (PresentedGroup.of k)) ∈ Set.range (sr : ZMod p → DihedralGroup p) := fun k => by
      rw [map_inv, map_inv]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, by rw [← inv_inv (ρ _), ← hj, inv_sr]⟩
      · rintro ⟨j, hj⟩
        exact ⟨j, by rw [← hj, inv_sr]⟩
    constructor
    · intro h k
      obtain ⟨c, hc, -⟩ := hL.1 k
      exact (hinv k).1 (h c _ (hE c _ ⟨k, hc, rfl⟩))
    · intro h i g hg
      exact (K.map_mem_range_sr_iff_of_isMeridian ρ (hE i _ ⟨f i, .refl _ _, rfl⟩) hg).1
        ((hinv (f i)).2 (h (f i)))
  rw [← hfox p, Braid.numFoxColourings_closureDiagram, ← Nat.card_coe_set_eq]
  have e1 : K.foxColourings p x ≃
      {t : {t : Fin n → DihedralGroup p // Braid.artinTuple w t = t} //
        ∀ k, t.1 k ∈ Set.range (sr : ZMod p → DihedralGroup p)} :=
    ((E.monoidHomCongrLeftEquiv.symm.trans (Braid.monoidHomArtinPresentedEquiv w)).subtypeEquiv
      fun ρ => key ρ)
  rw [Nat.card_congr e1]
  -- a tuple of reflections that the word fixes is a vector that the Burau matrix fixes
  symm
  refine Nat.card_eq_of_bijective (fun v => ⟨⟨fun k => sr (v.1 k), by
    rw [Braid.artinTuple_sr, v.2]⟩, fun k => ⟨_, rfl⟩⟩) ⟨fun v v' h => ?_, ?_⟩
  · exact Subtype.ext (funext fun k =>
      sr.inj (congrFun (congrArg (fun t => t.1.1) h) k))
  · rintro ⟨⟨t, ht⟩, hsr⟩
    choose v hv using id hsr
    obtain rfl : (fun k => sr (v k)) = t := funext hv
    rw [Braid.artinTuple_sr] at ht
    exact ⟨⟨v, funext fun k => sr.inj (congrFun ht k)⟩, rfl⟩

end Checks.FoxColouring
