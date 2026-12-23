/-
Tests for the hat link Floer homology groups of a link with numbered components.
-/
import Canon.KnotFloer.HatLinkHomologyOfLink
import Canon.Grid.Homology.Witnesses.TrefoilFive
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.KnotFloer.HatInvariance
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-!
# Tests for `KnotFloer.hatLinkHomologyOfLink`

* The notions of the library: the group `HL-hat_d(L, s)` is the grid homology group of the
  diagram, with integer coefficients and the signs of the sign assignment, in which the variables
  of the marked columns are set to zero, taken in the multi-grading whose entry at the component
  of the diagram through the `k`-th marked column is `s k`; it is isomorphic to
  `KnotFloer.hatLinkHomology` of the diagram for every choice of one column on each component.
* Properties: each group is finitely generated; finitely many of them are not zero, and each of
  these lies in the bidegree of a grid state, so that the entries of its multi-grading are
  integers or halves of integers; the choices are harmless, as two grid presentations of one
  link, with any marked columns and sign assignments, give isomorphic groups; isotopic links have
  isomorphic groups; renumbering the components of the link permutes the entries of the
  multi-grading.
* Values: for the unknot the group is `ℤ` in bidegree `(0, 0)` and zero in every other bidegree;
  for the Hopf link, among the multi-gradings whose entries add up to at least `1`, the only
  non-zero group is a copy of `ℤ` in Maslov grading `1` and multi-grading `(1/2, 1/2)`, and the
  multi-gradings `(1, 0)` and `(0, 1)` carry nothing; for the left-handed trefoil the groups vanish
  in Alexander gradings above `1`, and in Alexander grading `1` the only non-zero group is a copy
  of `ℤ`, in Maslov grading `2`.  Each value is found from one small grid diagram and then holds
  for every grid presentation of the link, every choice of marked columns and every sign
  assignment.
* Examples with every choice exhibited: the diagram of grid number two presents the unknot, the
  one of grid number four the Hopf link and the one of grid number five the left-handed trefoil,
  sign assignments exist, and the groups computed from these choices have the values above.
-/

namespace KnotFloer

namespace HatLinkHomologyOfLinkSanity

open scoped Manifold

section General

variable {l n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  {G : Grid.Diagram n} {marked : Fin l → Fin n}

/-- The numbering of the components: the `k`-th component of the link lies on the component of
the diagram through the column `marked k`. -/
theorem componentEquiv_apply (hG : G.PresentsAt marked L) (k : Fin l) :
    componentEquiv hG k = G.comp (marked k) :=
  rfl

/-- The columns whose variables are set to zero are the marked ones. -/
theorem image_marked_symm (hG : G.PresentsAt marked L) :
    Finset.univ.image (fun c => marked ((componentEquiv hG).symm c)) =
      Finset.univ.image marked := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨componentEquiv hG k, by rw [Equiv.symm_apply_apply]⟩

/-- The group `HL-hat_d(L, s)` is the grid homology group of the diagram, with integer
coefficients and the signs of the sign assignment, in which the variables of the marked columns
are set to zero: the group of Maslov grading `d` and of the Alexander multi-grading `t` whose
entry at the component of the diagram through the column `marked k` is `s k`. -/
theorem hatLinkHomologyOfLink_eq_gridHomology (hG : G.PresentsAt marked L)
    (S : Grid.SignAssignment n) (d : ℤ) (t : G.Component → ℚ) :
    hatLinkHomologyOfLink L G marked hG S d (fun k => t (G.comp (marked k))) =
      G.gridHomology ℤ S.sign (Finset.univ.image marked) d t := by
  unfold hatLinkHomologyOfLink hatLinkHomology
  dsimp only
  rw [image_marked_symm hG]
  have ht : (fun c => t (G.comp (marked ((componentEquiv hG).symm c)))) = t := funext fun c => by
    rw [← componentEquiv_apply hG, Equiv.apply_symm_apply]
  rw [ht]

/-- The same, for an arbitrary multi-grading `s` indexed by the components of the link: the entry
of the multi-grading of the diagram at a component is the entry of `s` at the component of the link
that lies on it. -/
theorem hatLinkHomologyOfLink_eq (hG : G.PresentsAt marked L) (S : Grid.SignAssignment n)
    (d : ℤ) (s : Fin l → ℚ) :
    hatLinkHomologyOfLink L G marked hG S d s =
      G.gridHomology ℤ S.sign (Finset.univ.image marked) d
        (fun c => s ((componentEquiv hG).symm c)) := by
  have h := hatLinkHomologyOfLink_eq_gridHomology hG S d (fun c => s ((componentEquiv hG).symm c))
  have hs : (fun k => s ((componentEquiv hG).symm (G.comp (marked k)))) = s := funext fun k => by
    rw [← componentEquiv_apply hG, Equiv.symm_apply_apply]
  rwa [hs] at h

/-- The link with `KnotFloer.hatLinkHomology`: for every sign assignment and every choice `u` of
one column on each component of the diagram, the hat link Floer group of the diagram in the
multi-grading `t` is isomorphic to the group `HL-hat_d(L, s)` whose entries are those of `t`,
read along the components of the link. -/
theorem nonempty_addEquiv_hatLinkHomology (hG : G.PresentsAt marked L)
    (S S' : Grid.SignAssignment n) (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (d : ℤ) (t : G.Component → ℚ) :
    Nonempty (hatLinkHomologyOfLink L G marked hG S d (fun k => t (G.comp (marked k))) ≃+
      hatLinkHomology G S' u d t) := by
  have he : ∀ k, (componentEquiv hG).symm (G.comp (marked k)) = k := fun k => by
    rw [← componentEquiv_apply hG, Equiv.symm_apply_apply]
  obtain ⟨φ⟩ := KnotFloer.nonempty_hatLinkHomology_addEquiv_of_presentsAt L G G marked marked
    hG hG (componentEquiv hG).symm he (componentEquiv hG).symm he S S'
    ⟨fun c => marked ((componentEquiv hG).symm c), fun c => (componentEquiv hG).apply_symm_apply c⟩
    u d (fun k => t (G.comp (marked k)))
  have ht : (fun c => t (G.comp (marked ((componentEquiv hG).symm c)))) = t := funext fun c => by
    rw [← componentEquiv_apply hG, Equiv.apply_symm_apply]
  have hB : hatLinkHomology G S' u d t =
      hatLinkHomology G S' u d (fun c => t (G.comp (marked ((componentEquiv hG).symm c)))) := by
    rw [ht]
  rw [hB]
  exact ⟨φ⟩

/-- Each group `HL-hat_d(L, s)` is a finitely generated abelian group. -/
theorem finite_hatLinkHomologyOfLink (hG : G.PresentsAt marked L) (S : Grid.SignAssignment n)
    (d : ℤ) (s : Fin l → ℚ) : Module.Finite ℤ (hatLinkHomologyOfLink L G marked hG S d s) := by
  rw [hatLinkHomologyOfLink_eq hG S d s]
  exact G.finite_gridHomology ℤ S.sign _ d _

/-- A bidegree in which the group `HL-hat_d(L, s)` is not zero is the bidegree of a grid state
`x`: `d` is its Maslov grading, and `s k` is its Alexander grading along the component of the
diagram through the column `marked k`, on which the `k`-th component of the link lies. -/
theorem exists_state_of_nontrivial (hG : G.PresentsAt marked L) (S : Grid.SignAssignment n)
    (d : ℤ) (s : Fin l → ℚ) (h : Nontrivial (hatLinkHomologyOfLink L G marked hG S d s)) :
    ∃ x : Equiv.Perm (Fin n), G.maslov x = d ∧ ∀ k, G.alexander x (G.comp (marked k)) = s k := by
  rw [hatLinkHomologyOfLink_eq hG S d s] at h
  obtain ⟨x, hx, hs⟩ := G.exists_state_of_nontrivial_gridHomology ℤ (S.isSignFunction ℤ)
    (Finset.univ.image marked)
    (fun c => ⟨marked ((componentEquiv hG).symm c), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (componentEquiv hG).apply_symm_apply c⟩) d _ h
  refine ⟨x, hx, fun k => ?_⟩
  rw [hs]
  change s ((componentEquiv hG).symm (componentEquiv hG k)) = s k
  rw [Equiv.symm_apply_apply]

/-- The group `HL-hat_d(L, s)` is zero unless every entry of `s` is an integer or half an
integer. -/
theorem exists_int_two_mul_of_nontrivial (hG : G.PresentsAt marked L)
    (S : Grid.SignAssignment n) (d : ℤ) (s : Fin l → ℚ)
    (h : Nontrivial (hatLinkHomologyOfLink L G marked hG S d s)) (k : Fin l) :
    ∃ a : ℤ, 2 * s k = a := by
  obtain ⟨x, -, hs⟩ := exists_state_of_nontrivial hG S d s h
  rw [← hs k]
  exact G.exists_int_two_mul_alexander x _

/-- The groups `HL-hat_d(L, s)` are not zero in finitely many bidegrees only. -/
theorem finite_setOf_nontrivial (hG : G.PresentsAt marked L) (S : Grid.SignAssignment n) :
    {p : ℤ × (Fin l → ℚ) | Nontrivial (hatLinkHomologyOfLink L G marked hG S p.1 p.2)}.Finite := by
  have hfin := G.finite_setOf_nontrivial_gridHomology ℤ (S.isSignFunction ℤ)
    (Finset.univ.image marked)
    (fun c => ⟨marked ((componentEquiv hG).symm c), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (componentEquiv hG).apply_symm_apply c⟩)
  have hinj : Function.Injective (fun p : ℤ × (Fin l → ℚ) =>
      ((p.1, fun c => p.2 ((componentEquiv hG).symm c)) : ℤ × (G.Component → ℚ))) := by
    intro p q hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
    refine Prod.ext h1 (funext fun k => ?_)
    have := congrFun h2 (componentEquiv hG k)
    simpa using this
  refine (hfin.preimage hinj.injOn).subset fun p hp => ?_
  rw [Set.mem_ofPred_eq, hatLinkHomologyOfLink_eq hG S p.1 p.2] at hp
  exact hp

/-- The choices are harmless: two grid presentations of one link with numbered components, with
any marked columns and any sign assignments, give isomorphic groups in every Maslov grading and
every Alexander multi-grading. -/
theorem nonempty_addEquiv_of_presentsAt {n' : ℕ} {G' : Grid.Diagram n'} {marked' : Fin l → Fin n'}
    (hG : G.PresentsAt marked L) (hG' : G'.PresentsAt marked' L) (S : Grid.SignAssignment n)
    (S' : Grid.SignAssignment n') (d : ℤ) (s : Fin l → ℚ) :
    Nonempty (hatLinkHomologyOfLink L G marked hG S d s ≃+
      hatLinkHomologyOfLink L G' marked' hG' S' d s) :=
  KnotFloer.nonempty_hatLinkHomology_addEquiv_of_presentsAt L G G' marked marked' hG hG'
    (componentEquiv hG).symm (fun k => by rw [← componentEquiv_apply hG, Equiv.symm_apply_apply])
    (componentEquiv hG').symm
    (fun k => by rw [← componentEquiv_apply hG', Equiv.symm_apply_apply]) S S' _ _ d s

/-- The groups are invariants of the isotopy class of the link with numbered components: grid
presentations of two isotopic links give isomorphic groups. -/
theorem nonempty_addEquiv_of_isotopic {n' : ℕ} {G' : Grid.Diagram n'} {marked' : Fin l → Fin n'}
    {L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hL : L.IsotopicB L') (hG : G.PresentsAt marked L) (hG' : G'.PresentsAt marked' L')
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n') (d : ℤ) (s : Fin l → ℚ) :
    Nonempty (hatLinkHomologyOfLink L G marked hG S d s ≃+
      hatLinkHomologyOfLink L' G' marked' hG' S' d s) :=
  nonempty_addEquiv_of_presentsAt (hG.of_isotopic hL) hG' S S' d s

/-- Renumbering the components of the link renumbers the marked columns and the entries of the
Alexander multi-grading in the same way. -/
theorem hatLinkHomologyOfLink_reindex (hG : G.PresentsAt marked L) (S : Grid.SignAssignment n)
    (σ : Equiv.Perm (Fin l)) (d : ℤ) (s : Fin l → ℚ) :
    hatLinkHomologyOfLink (L.reindex σ) G (marked ∘ σ) (hG.reindex σ) S d (s ∘ σ) =
      hatLinkHomologyOfLink L G marked hG S d s := by
  rw [hatLinkHomologyOfLink_eq (hG.reindex σ) S d (s ∘ σ), hatLinkHomologyOfLink_eq hG S d s]
  have himg : Finset.univ.image (marked ∘ σ) = Finset.univ.image marked := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ => ⟨σ k, hk⟩, fun ⟨k, hk⟩ => ⟨σ.symm k, by rw [Equiv.apply_symm_apply, hk]⟩⟩
  have hs : (fun c => (s ∘ σ) ((componentEquiv (hG.reindex σ)).symm c)) =
      fun c => s ((componentEquiv hG).symm c) := funext fun c => by
    have h1 : componentEquiv hG (σ ((componentEquiv (hG.reindex σ)).symm c)) = c :=
      (componentEquiv (hG.reindex σ)).apply_symm_apply c
    have h2 : (componentEquiv hG).symm c = σ ((componentEquiv (hG.reindex σ)).symm c) :=
      (Equiv.symm_apply_eq _).2 h1.symm
    rw [Function.comp_apply, h2]
  rw [himg, hs]

end General

section Unknot

/-- The unknot, from the grid diagram of grid number two with the `O`s on the diagonal: for every
link `L` that the diagram presents through its first column and for every sign assignment, the
group `HL-hat_0(L, 0)` is infinite cyclic. -/
theorem unknotTwo_zero {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2).PresentsAt ![0] L)
    (S : Grid.SignAssignment 2) :
    Nonempty (hatLinkHomologyOfLink L (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) :
      Grid.Diagram 2) ![0] hG S 0 (fun _ => 0) ≃ₗ[ℤ] ℤ) := by
  have hG' : Grid.Diagram.unknotTwo.PresentsAt ![0] L := hG
  have key : Nonempty (hatLinkHomologyOfLink L Grid.Diagram.unknotTwo ![0] hG' S 0
      (fun _ => 0) ≃ₗ[ℤ] ℤ) := by
    rw [hatLinkHomologyOfLink_eq hG' S 0 (fun _ => 0)]
    have himg : Finset.univ.image (![0] : Fin 1 → Fin 2) = {0} := by decide
    rw [himg, Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact Grid.Diagram.unknotTwo_blockedHomology_hat ℤ S.sign
  exact key

/-- The unknot, from the same diagram: the groups `HL-hat_d(L, s)` with `(d, s) ≠ (0, 0)` vanish.
Among them is the group in bidegree `(-1, -1)`, which is not zero when the variables of both
columns are set to zero. -/
theorem unknotTwo_subsingleton
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2).PresentsAt ![0] L)
    (S : Grid.SignAssignment 2) (d : ℤ) (s : Fin 1 → ℚ) (h : (d, s) ≠ (0, fun _ => 0)) :
    Subsingleton (hatLinkHomologyOfLink L (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) :
      Grid.Diagram 2) ![0] hG S d s) := by
  have hG' : Grid.Diagram.unknotTwo.PresentsAt ![0] L := hG
  have key : Subsingleton (hatLinkHomologyOfLink L Grid.Diagram.unknotTwo ![0] hG' S d s) := by
    rw [hatLinkHomologyOfLink_eq hG' S d s]
    have himg : Finset.univ.image (![0] : Fin 1 → Fin 2) = {0} := by decide
    rw [himg, Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    refine Grid.Diagram.unknotTwo_blockedHomology_hat_subsingleton ℤ S.sign d _ fun h0 => h ?_
    obtain ⟨hd, hs⟩ := Prod.mk.inj h0
    refine Prod.ext hd (funext fun k => ?_)
    have := congrFun hs (componentEquiv hG' k)
    simpa using this
  exact key

/-- The grid diagram of grid number two with the `O`s on the diagonal and the `X`s on the
antidiagonal presents the unknot, the circle `t ↦ (cos t, sin t, 0)`, through its first column. -/
theorem presentsAt_unknotTwo :
    (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2).PresentsAt ![0]
      Knot.unknot.toSphere :=
  (Grid.Diagram.presentsAt_toSphere Grid.Diagram.unknotTwo_bijective
    (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.unknotTwo_injective)).of_isotopic
    Grid.Diagram.isotopic_gridLink_unknotTwo.toSphere

/-- The unknot, from every grid presentation: if a grid diagram of any grid number presents the
unknot, then for every marked column and every sign assignment the group `HL-hat_0(U, 0)` is
infinite cyclic and the groups `HL-hat_d(U, s)` with `(d, s) ≠ (0, 0)` vanish. -/
theorem unknot {n : ℕ} {G : Grid.Diagram n} {marked : Fin 1 → Fin n}
    (hG : G.PresentsAt marked Knot.unknot.toSphere) (S : Grid.SignAssignment n) :
    Nonempty (hatLinkHomologyOfLink Knot.unknot.toSphere G marked hG S 0 (fun _ => 0) ≃+ ℤ) ∧
      ∀ (d : ℤ) (s : Fin 1 → ℚ), (d, s) ≠ (0, fun _ => 0) →
        Subsingleton (hatLinkHomologyOfLink Knot.unknot.toSphere G marked hG S d s) := by
  obtain ⟨S₂⟩ := Grid.nonempty_signAssignment 2
  have h₂ := presentsAt_unknotTwo
  refine ⟨?_, fun d s h => ?_⟩
  · obtain ⟨φ⟩ := nonempty_addEquiv_of_presentsAt hG h₂ S S₂ 0 (fun _ => 0)
    obtain ⟨ψ⟩ := unknotTwo_zero h₂ S₂
    exact ⟨φ.trans ψ.toAddEquiv⟩
  · obtain ⟨φ⟩ := nonempty_addEquiv_of_presentsAt hG h₂ S S₂ d s
    have := unknotTwo_subsingleton h₂ S₂ d s h
    exact φ.toEquiv.subsingleton

/-- The unknot, with every choice exhibited: the link is the unknot, the diagram is the one of
grid number two, which presents it through its first column, and a sign assignment exists.  The
group `HL-hat_0(U, 0)` computed from them is infinite cyclic, and the groups `HL-hat_d(U, s)` with
`(d, s) ≠ (0, 0)` vanish. -/
theorem unknot_gridTwo :
    ∃ S : Grid.SignAssignment 2,
      Nonempty (hatLinkHomologyOfLink Knot.unknot.toSphere
          (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide)) ![0] presentsAt_unknotTwo S 0
          (fun _ => 0) ≃+ ℤ) ∧
        ∀ (d : ℤ) (s : Fin 1 → ℚ), (d, s) ≠ (0, fun _ => 0) →
          Subsingleton (hatLinkHomologyOfLink Knot.unknot.toSphere
            (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide)) ![0] presentsAt_unknotTwo S d s) := by
  obtain ⟨S⟩ := Grid.nonempty_signAssignment 2
  exact ⟨S, unknot presentsAt_unknotTwo S⟩

end Unknot

section Hopf

/-- The Hopf link, from the grid diagram of grid number four with the `O`s on the diagonal and
each `X` two rows higher, its two components through the columns `0` and `1`: the group in Maslov
grading `1` and Alexander multi-grading `(1/2, 1/2)` is infinite cyclic, for every sign
assignment. -/
theorem hopfFour_top {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hG : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).PresentsAt
      ![0, 1] L) (S : Grid.SignAssignment 4) :
    Nonempty (hatLinkHomologyOfLink L (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) :
      Grid.Diagram 4) ![0, 1] hG S 1 (fun _ => 1 / 2) ≃ₗ[ℤ] ℤ) := by
  have hG' : Grid.Diagram.hopfFour.PresentsAt ![0, 1] L := hG
  have key : Nonempty (hatLinkHomologyOfLink L Grid.Diagram.hopfFour ![0, 1] hG' S 1
      (fun _ => 1 / 2) ≃ₗ[ℤ] ℤ) := by
    rw [hatLinkHomologyOfLink_eq hG' S 1 (fun _ => 1 / 2),
      Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact Grid.Diagram.hopfFour_blockedHomology_top ℤ S.sign _
  exact key

/-- The Hopf link, from the same diagram: among the Alexander multi-gradings whose entries add up
to at least `1`, all groups other than the one in Maslov grading `1` and multi-grading
`(1/2, 1/2)` vanish.  The multi-gradings `(1, 0)` and `(0, 1)`, with the same sum of entries,
carry no homology. -/
theorem hopfFour_subsingleton
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hG : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).PresentsAt
      ![0, 1] L) (S : Grid.SignAssignment 4) (d : ℤ) (s : Fin 2 → ℚ) (hs : 1 ≤ s 0 + s 1)
    (h : (d, s) ≠ (1, fun _ => 1 / 2)) :
    Subsingleton (hatLinkHomologyOfLink L (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) :
      Grid.Diagram 4) ![0, 1] hG S d s) := by
  have hG' : Grid.Diagram.hopfFour.PresentsAt ![0, 1] L := hG
  have key : Subsingleton (hatLinkHomologyOfLink L Grid.Diagram.hopfFour ![0, 1] hG' S d s) := by
    rw [hatLinkHomologyOfLink_eq hG' S d s,
      Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    refine Grid.Diagram.hopfFour_blockedHomology_subsingleton ℤ S.sign _ d _ ?_ fun h0 => h ?_
    · rw [Equiv.sum_comp (componentEquiv hG').symm s, Fin.sum_univ_two]
      exact hs
    · obtain ⟨hd, hs'⟩ := Prod.mk.inj h0
      refine Prod.ext hd (funext fun k => ?_)
      have := congrFun hs' (componentEquiv hG' k)
      simpa using this
  exact key

/-- The grid diagram of grid number four with the `O`s on the diagonal and each `X` two rows
higher presents the Hopf link of the circles `t ↦ (cos t, sin t, 0)` and
`t ↦ (1 + cos t, 0, sin t)`, the first through the column `0` and the second through the
column `1`. -/
theorem presentsAt_hopfFour :
    (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).PresentsAt ![0, 1]
      Knot.hopfLink.toSphere :=
  (Grid.Diagram.presentsAt_toSphere Grid.Diagram.hopfFour_bijective
    (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.hopfFour_injective)).of_isotopic
    Grid.Diagram.isotopic_gridLink_hopfFour.toSphere

/-- The Hopf link, from every grid presentation: if a grid diagram of any grid number presents
the Hopf link, then for all marked columns and every sign assignment the group in Maslov grading
`1` and Alexander multi-grading `(1/2, 1/2)` is infinite cyclic, and among the multi-gradings
whose entries add up to at least `1` all other groups vanish. -/
theorem hopfLink {n : ℕ} {G : Grid.Diagram n} {marked : Fin 2 → Fin n}
    (hG : G.PresentsAt marked Knot.hopfLink.toSphere) (S : Grid.SignAssignment n) :
    Nonempty (hatLinkHomologyOfLink Knot.hopfLink.toSphere G marked hG S 1
        (fun _ => 1 / 2) ≃+ ℤ) ∧
      ∀ (d : ℤ) (s : Fin 2 → ℚ), 1 ≤ s 0 + s 1 → (d, s) ≠ (1, fun _ => 1 / 2) →
        Subsingleton (hatLinkHomologyOfLink Knot.hopfLink.toSphere G marked hG S d s) := by
  obtain ⟨S₄⟩ := Grid.nonempty_signAssignment 4
  have h₄ := presentsAt_hopfFour
  refine ⟨?_, fun d s hs h => ?_⟩
  · obtain ⟨φ⟩ := nonempty_addEquiv_of_presentsAt hG h₄ S S₄ 1 (fun _ => 1 / 2)
    obtain ⟨ψ⟩ := hopfFour_top h₄ S₄
    exact ⟨φ.trans ψ.toAddEquiv⟩
  · obtain ⟨φ⟩ := nonempty_addEquiv_of_presentsAt hG h₄ S S₄ d s
    have := hopfFour_subsingleton h₄ S₄ d s hs h
    exact φ.toEquiv.subsingleton

/-- The Hopf link, with every choice exhibited: the link is the Hopf link, the diagram is the one
of grid number four, which presents it through the columns `0` and `1`, and a sign assignment
exists.  The group computed from them in Maslov grading `1` and Alexander multi-grading
`(1/2, 1/2)` is infinite cyclic, and among the multi-gradings whose entries add up to at least `1`
all other groups vanish. -/
theorem hopfLink_gridFour :
    ∃ S : Grid.SignAssignment 4,
      Nonempty (hatLinkHomologyOfLink Knot.hopfLink.toSphere
          (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide)) ![0, 1] presentsAt_hopfFour S 1
          (fun _ => 1 / 2) ≃+ ℤ) ∧
        ∀ (d : ℤ) (s : Fin 2 → ℚ), 1 ≤ s 0 + s 1 → (d, s) ≠ (1, fun _ => 1 / 2) →
          Subsingleton (hatLinkHomologyOfLink Knot.hopfLink.toSphere
            (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide)) ![0, 1] presentsAt_hopfFour S d s) := by
  obtain ⟨S⟩ := Grid.nonempty_signAssignment 4
  exact ⟨S, hopfLink presentsAt_hopfFour S⟩

end Hopf

section Trefoil

/-- The left-handed trefoil, from every grid presentation: if a grid diagram of any grid number
presents the left-handed trefoil, then for every marked column and every sign assignment the
group `HL-hat_2(T, 1)` is infinite cyclic, the groups `HL-hat_d(T, 1)` with `d ≠ 2` vanish, and so
do all groups in Alexander gradings above `1`, the genus of the trefoil. -/
theorem leftTrefoil {n : ℕ} {G : Grid.Diagram n} {marked : Fin 1 → Fin n}
    (hG : G.PresentsAt marked Knot.leftTrefoil.toSphere) (S : Grid.SignAssignment n) :
    Nonempty (hatLinkHomologyOfLink Knot.leftTrefoil.toSphere G marked hG S 2
        (fun _ => 1) ≃+ ℤ) ∧
      (∀ d : ℤ, d ≠ 2 →
        Subsingleton (hatLinkHomologyOfLink Knot.leftTrefoil.toSphere G marked hG S d
          (fun _ => 1))) ∧
      ∀ (d : ℤ) (s : Fin 1 → ℚ), 1 < s 0 →
        Subsingleton (hatLinkHomologyOfLink Knot.leftTrefoil.toSphere G marked hG S d s) := by
  obtain ⟨S₅⟩ := Grid.nonempty_signAssignment 5
  have h₅ := Grid.Diagram.presentsAt_leftTrefoil
  have himg : Finset.univ.image (![0] : Fin 1 → Fin 5) = {0} := by decide
  have key : ∀ (d : ℤ) (s : Fin 1 → ℚ),
      hatLinkHomologyOfLink Knot.leftTrefoil.toSphere Grid.Diagram.trefoilFive ![0] h₅ S₅ d s =
        Grid.Diagram.trefoilFive.blockedHomology ℤ S₅.sign {0} d
          (fun c => s ((componentEquiv h₅).symm c)) := fun d s => by
    rw [hatLinkHomologyOfLink_eq h₅ S₅ d s, himg,
      Grid.Diagram.gridHomology_eq _ ℤ S₅.sign _ (S₅.isSignFunction ℤ)]
  refine ⟨?_, fun d hd => ?_, fun d s hs => ?_⟩
  · obtain ⟨φ⟩ := nonempty_addEquiv_of_presentsAt hG h₅ S S₅ 2 (fun _ => 1)
    obtain ⟨ψ⟩ := Grid.Diagram.trefoilFive_blockedHomology_two_one ℤ S₅.sign
    rw [key] at φ
    exact ⟨φ.trans ψ.toAddEquiv⟩
  · obtain ⟨φ⟩ := nonempty_addEquiv_of_presentsAt hG h₅ S S₅ d (fun _ => 1)
    rw [key] at φ
    have := Grid.Diagram.trefoilFive_blockedHomology_one_subsingleton ℤ S₅.sign d hd
    exact φ.toEquiv.subsingleton
  · obtain ⟨φ⟩ := nonempty_addEquiv_of_presentsAt hG h₅ S S₅ d s
    rw [key] at φ
    have := Grid.Diagram.trefoilFive_blockedHomology_subsingleton_of_lt ℤ S₅.sign d
      (fun c => s ((componentEquiv h₅).symm c)) fun c => by
        rw [Subsingleton.elim ((componentEquiv h₅).symm c) 0]
        exact hs
    exact φ.toEquiv.subsingleton

/-- The grid diagram of grid number five with the `O` of column `i` in row `i` and its `X` in row
`i + 2` modulo `5` presents the left-handed trefoil, the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`, through its first column. -/
theorem presentsAt_trefoilFive :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Grid.Diagram 5).PresentsAt ![0] Knot.leftTrefoil.toSphere :=
  Grid.Diagram.presentsAt_leftTrefoil

/-- The left-handed trefoil, with every choice exhibited: the knot is the left-handed trefoil, the
diagram is the one of grid number five, which presents it through its first column, and a sign
assignment exists.  The group `HL-hat_2(T, 1)` computed from them is infinite cyclic, the groups
`HL-hat_d(T, 1)` with `d ≠ 2` vanish, and so do all groups in Alexander gradings above `1`. -/
theorem leftTrefoil_gridFive :
    ∃ S : Grid.SignAssignment 5,
      Nonempty (hatLinkHomologyOfLink Knot.leftTrefoil.toSphere
          (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
            Grid.Diagram 5) ![0] presentsAt_trefoilFive S 2 (fun _ => 1) ≃+ ℤ) ∧
        (∀ d : ℤ, d ≠ 2 →
          Subsingleton (hatLinkHomologyOfLink Knot.leftTrefoil.toSphere
            (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
              Grid.Diagram 5) ![0] presentsAt_trefoilFive S d (fun _ => 1))) ∧
        ∀ (d : ℤ) (s : Fin 1 → ℚ), 1 < s 0 →
          Subsingleton (hatLinkHomologyOfLink Knot.leftTrefoil.toSphere
            (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
              Grid.Diagram 5) ![0] presentsAt_trefoilFive S d s) := by
  obtain ⟨S⟩ := Grid.nonempty_signAssignment 5
  exact ⟨S, leftTrefoil presentsAt_trefoilFive S⟩

end Trefoil

end HatLinkHomologyOfLinkSanity

end KnotFloer
