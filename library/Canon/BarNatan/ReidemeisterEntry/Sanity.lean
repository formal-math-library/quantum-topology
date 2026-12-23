/-
Tests of the chain maps of the Reidemeister moves.
-/
import Canon.BarNatan.ReidemeisterEntry
import Canon.Lemmas.BarNatan.DiskTorsion
import Canon.Lemmas.BarNatan.MovieLocalSign
import Canon.Lemmas.BarNatan.MovieNoJunk
import Canon.Lemmas.BarNatan.MovieReidemeisterThreeSign
import Canon.Lemmas.BarNatan.ReducedRowColumn
import Canon.Lemmas.BarNatan.ReidemeisterOneEntry
import Canon.Lemmas.BarNatan.ReidemeisterOneReduction
import Canon.Lemmas.BarNatan.ReidemeisterThreeEntry
import Canon.Lemmas.BarNatan.ReidemeisterThreeMonkey
import Canon.Lemmas.BarNatan.ReidemeisterTwoEntry
import Canon.Lemmas.BarNatan.ReidemeisterTwoReduction
import Canon.Lemmas.BarNatan.TriangleConeIdent
import Canon.Lemmas.BarNatan.TriangleConeIdentInv
import Canon.Lemmas.BarNatan.TriangleFigureNine
import Canon.Lemmas.BarNatan.TriangleReversedTorsion
import Canon.Lemmas.BarNatan.TriangleVariantTorsion

/-!
# Tests of the chain maps of the Reidemeister moves

The entries `BarNatan.kinkEntry`, `BarNatan.kinkEntryInv`, `BarNatan.bigonEntry`,
`BarNatan.bigonEntryInv`, `BarNatan.triangleEntry`, `BarNatan.triangleEntryInv` are tested
against the facts that the source states about the morphisms `F` and `G` of its Figures 5, 6
and 9:

* first move: `G F = I`, `d F = 0`, `F G - I + h d = 0`, the two pictures of Figure 5 for the
  curl of the source with their signs, and upside down for the mirror curl, the entries off the
  smoothing with the circle vanish, and the degrees of the cobordisms;
* second move: `G F = I`, `F G - I = -(d h + h d)`, `d F = 0`, `G d = 0`, the conditions
  `h h = 0`, `h F = 0`, `G h = 0` on a strong deformation retract, and the values of all
  entries: the product cobordism at the smoothing `01`, a saddle with a disk at the smoothing
  with the circle, zero at the other two;
* third move: the two composites are the identities up to the homotopies, both maps commute
  with the differentials, and for three strands at the heights `0`, `1`, `2` the entries away
  from the contracted smoothings are the disks between equal pictures, with the sign `-1` at
  the smoothing `111`, and the entry between the two smoothings with a circle is the monkey
  saddle with a cap and a cup that Figure 9 and Remark 4.6 of the source single out;
* the maps of the third move are determined up to sign and homotopy, for all orders of the
  heights and all directions: every homotopy equivalence of degree `0` between the brackets
  is homotopic to the map or to its negative;
* the five smoothings of each cone are five different pictures without circles, paired with
  those of the other cone by their arcs, and the entries between them are given also for the
  variant of the move in which the other layer has the bigon and for an order of the heights in
  which the cut crossing is the second one;
* the map backwards is the composite of Figure 8 with the two triangles exchanged, for all orders of
  the heights;
* the product cobordisms among the arrows of Figure 9: one with the sign `-1`, five with `+1`;
* for all three moves the entries are those of homotopy equivalences of degree `0` between the
  brackets of the oriented local pictures.
* the pieces the entries are built from: the cobordisms made of disks and their degrees, the
  homotopy that contracts the circle of the bigon, and the smoothings that the homotopies of
  the third move contract with the identification of the others.
-/

namespace BarNatan.ReidemeisterEntrySanity

open CategoryTheory TangleDiagram

/-! ### The cobordisms made of disks -/

set_option maxRecDepth 100000 in
/-- Between a smoothing without loops and itself the cobordism made of disks is the product
cobordism: for the strand and for the two parallel strands. -/
theorem disks_self :
    Cobordism.disks (strand.smoothing ![]) (strand.smoothing ![]) = Cobordism.id _ ∧
      Cobordism.disks (parallel.smoothing ![]) (parallel.smoothing ![]) = Cobordism.id _ := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The disks between the smoothing `01` of the bigon and the two parallel strands are inverse
to each other: they are product cobordisms between equal pictures. -/
theorem disks_bigon_comp_disks :
    (Cobordism.disks (bigon.smoothing ![false, true]) (parallel.smoothing ![])).compSearch
        (Cobordism.disks (parallel.smoothing ![]) (bigon.smoothing ![false, true])) =
          Cobordism.id _ ∧
      (Cobordism.disks (parallel.smoothing ![]) (bigon.smoothing ![false, true])).compSearch
        (Cobordism.disks (bigon.smoothing ![false, true]) (parallel.smoothing ![])) =
          Cobordism.id _ := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The degrees of the cobordisms of the first Reidemeister move: the curtain with a disk on
the circle has degree `1`, the curtain with a punctured torus on the circle and the curtain
joined to the circle have degree `-1`, in both directions and for both curls. -/
theorem degree_kink (b : Bool) :
    (Cobordism.disks ((kink b).smoothing ![b]) (strand.smoothing ![])).degree = 1 ∧
      (Cobordism.disks (strand.smoothing ![]) ((kink b).smoothing ![b])).degree = 1 ∧
      (Cobordism.disksOfGenus ((kink b).smoothing ![b]) (strand.smoothing ![]) 1).degree = -1 ∧
      (Cobordism.disksOfGenus (strand.smoothing ![]) ((kink b).smoothing ![b]) 1).degree = -1 ∧
      (Cobordism.ofLabel (O := (kink b).smoothing ![b]) (O' := strand.smoothing ![])
        (fun _ => ()) (fun _ => rfl) fun _ => rfl).degree = -1 := by
  revert b
  decide +kernel

set_option maxRecDepth 100000 in
/-- The degrees of the cobordisms of the second Reidemeister move: the disk that caps the circle
of the bigon off and the disk that creates it have degree `1`; the cobordisms made of disks
between a smoothing of the bigon and the parallel strands have degree `0`, a disk on the circle
and a saddle, or a product cobordism. -/
theorem degree_bigon :
    (Cobordism.disks (bigon.smoothing ![true, false]) (bigon.smoothing ![false, false])).degree =
        1 ∧
      (Cobordism.disks (bigon.smoothing ![true, true]) (bigon.smoothing ![true, false])).degree =
        1 ∧
      (Cobordism.disks (bigon.smoothing ![true, false]) (parallel.smoothing ![])).degree = 0 ∧
      (Cobordism.disks (parallel.smoothing ![]) (bigon.smoothing ![true, false])).degree = 0 ∧
      (Cobordism.disks (bigon.smoothing ![false, true]) (parallel.smoothing ![])).degree = 0 ∧
      (Cobordism.disks (parallel.smoothing ![]) (bigon.smoothing ![false, true])).degree = 0 := by
  decide +kernel

/-! ### The first Reidemeister move -/

/-- **`G F = I`** (the relation `T`): creating a curl and removing it again is the identity of
the strand, for both curls. -/
theorem kinkEntryInv_comp_kinkEntry (b : Bool) (t : strand.State) :
    kinkEntryInv b t ![b] ≫ kinkEntry b ![b] t = 𝟙 _ := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  cases b
  · have h := kinkRetractBot.F_comp_G
    rw [kinkRetractBot_eq.1, kinkRetractBot_eq.2] at h
    unfold kinkEntry kinkEntryInv
    rw [if_pos rfl, if_pos rfl]
    exact h
  · have h := kinkRetractTop.F_comp_G
    rw [kinkRetractTop_eq.1, kinkRetractTop_eq.2] at h
    unfold kinkEntry kinkEntryInv
    rw [if_pos rfl, if_pos rfl]
    exact h

set_option maxRecDepth 100000 in
/-- **`G⁰` for the curl of the source**: a vertical curtain beside a disk that caps the circle
off, two components of genus `0`, with coefficient `1`. -/
theorem kinkEntry_false (t : strand.State) :
    kinkEntry false ![false] t =
      Cob3l.homMk (Cobordism.ofLabel Sum.isRight (fun _ => rfl) fun _ => rfl) := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  have h : Cobordism.disks ((kink false).smoothing ![false]) (strand.smoothing ![]) =
      Cobordism.ofLabel Sum.isRight (fun _ => rfl) fun _ => rfl := by decide +kernel
  unfold kinkEntry
  rw [if_pos rfl]
  exact congrArg Cob3l.homMk h

set_option maxRecDepth 100000 in
/-- **`F⁰` for the curl of the source**: a vertical curtain beside a punctured torus that
creates the circle, minus the curtain joined to the circle by a tube. -/
theorem kinkEntryInv_false (t : strand.State) :
    kinkEntryInv false t ![false] =
      Cob3l.homMk
          { Cobordism.ofLabel (O := strand.smoothing t) (O' := (kink false).smoothing ![false])
              Sum.isRight (fun _ => rfl) fun _ => rfl with
            genus := fun x => if x.isRight then 1 else 0
            genus_congr := fun _ _ h => congrArg (fun b : Bool => if b then 1 else 0) h } -
        Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl) := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  have h : Cobordism.disksOfGenus (strand.smoothing ![]) ((kink false).smoothing ![false]) 1 =
      { Cobordism.ofLabel Sum.isRight (fun _ => rfl) fun _ => rfl with
        genus := fun x => if x.isRight then 1 else 0
        genus_congr := fun _ _ h => congrArg (fun b : Bool => if b then 1 else 0) h } := by
    decide +kernel
  unfold kinkEntryInv
  rw [if_pos rfl]
  exact congrArg (fun C => Cob3l.homMk C -
    Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl)) h

set_option maxRecDepth 100000 in
/-- **The chain map that removes the mirror curl**: `F⁰` upside down, a vertical curtain beside a
punctured torus that ends at the circle, minus the curtain joined to the circle by a tube. -/
theorem kinkEntry_true (t : strand.State) :
    kinkEntry true ![true] t =
      Cob3l.homMk
          { Cobordism.ofLabel (O := (kink true).smoothing ![true]) (O' := strand.smoothing t)
              Sum.isRight (fun _ => rfl) fun _ => rfl with
            genus := fun x => if x.isRight then 1 else 0
            genus_congr := fun _ _ h => congrArg (fun b : Bool => if b then 1 else 0) h } -
        Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl) := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  have h : Cobordism.disksOfGenus ((kink true).smoothing ![true]) (strand.smoothing ![]) 1 =
      { Cobordism.ofLabel Sum.isRight (fun _ => rfl) fun _ => rfl with
        genus := fun x => if x.isRight then 1 else 0
        genus_congr := fun _ _ h => congrArg (fun b : Bool => if b then 1 else 0) h } := by
    decide +kernel
  unfold kinkEntry
  rw [if_pos rfl]
  exact congrArg (fun C => Cob3l.homMk C -
    Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl)) h

set_option maxRecDepth 100000 in
/-- **The chain map that creates the mirror curl**: `G⁰` upside down, a vertical curtain beside a
disk that creates the circle, with coefficient `1`. -/
theorem kinkEntryInv_true (t : strand.State) :
    kinkEntryInv true t ![true] =
      Cob3l.homMk (Cobordism.ofLabel Sum.isRight (fun _ => rfl) fun _ => rfl) := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  have h : Cobordism.disks (strand.smoothing ![]) ((kink true).smoothing ![true]) =
      Cobordism.ofLabel Sum.isRight (fun _ => rfl) fun _ => rfl := by decide +kernel
  unfold kinkEntryInv
  rw [if_pos rfl]
  exact congrArg Cob3l.homMk h

/-- The chain map that removes a curl has no entry from the smoothing of the curl without a
circle. -/
theorem kinkEntry_of_ne (b : Bool) (s : Fin 1 → Bool) (t : strand.State) (h : s ≠ ![b]) :
    kinkEntry b s t = 0 :=
  if_neg h

/-- The chain map that creates a curl has no entry to the smoothing of the curl without a
circle. -/
theorem kinkEntryInv_of_ne (b : Bool) (t : strand.State) (s : Fin 1 → Bool) (h : s ≠ ![b]) :
    kinkEntryInv b t s = 0 :=
  if_neg h

/-- **`d F = 0`**, for the curl of the source, whose `0`-smoothing has the circle: the chain map
that creates the curl, followed by the edge of the cube of the curl, vanishes. -/
theorem kinkEntryInv_comp_cubeEdgeMap (t : strand.State) :
    kinkEntryInv false t ![false] ≫ (kink false).cubeEdgeMap ![false] ![true] = 0 := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  have h := kinkRetractBot.F_comp_edge
  rw [kinkRetractBot_eq.2] at h
  unfold kinkEntryInv
  rw [if_pos rfl]
  exact h

/-- For the other curl, whose `1`-smoothing has the circle, the edge of the cube followed by
the chain map that removes the curl vanishes. -/
theorem cubeEdgeMap_comp_kinkEntry (t : strand.State) :
    (kink true).cubeEdgeMap ![false] ![true] ≫ kinkEntry true ![true] t = 0 := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  have h := kinkRetractTop.edge_comp_G
  rw [kinkRetractTop_eq.2] at h
  unfold kinkEntry
  rw [if_pos rfl]
  exact h

/-- **`F G - I + h d = 0`** (the relation `4Tu`), for the curl of the source: removing the curl
and creating it again differs from the identity of the smoothing with the circle by the edge of
the cube followed by a homotopy. -/
theorem exists_cubeEdgeMap_comp_add_kinkEntry_comp_kinkEntryInv (t : strand.State) :
    ∃ k : Cob3l.of ((kink false).smoothing ![true]) ⟶ Cob3l.of ((kink false).smoothing ![false]),
      (kink false).cubeEdgeMap ![false] ![true] ≫ k +
        kinkEntry false ![false] t ≫ kinkEntryInv false t ![false] = 𝟙 _ := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  refine ⟨kinkRetractBot.k, ?_⟩
  have h := kinkRetractBot.edge_comp_k
  rw [kinkRetractBot_eq.1, kinkRetractBot_eq.2] at h
  unfold kinkEntry kinkEntryInv
  rw [if_pos rfl, if_pos rfl]
  exact h

/-- The entries of the two chain maps of the first Reidemeister move at the smoothing with the
circle are not zero. -/
theorem kinkEntry_ne_zero (b : Bool) (t : strand.State) :
    kinkEntry b ![b] t ≠ 0 ∧ kinkEntryInv b t ![b] ≠ 0 := by
  have h1 := kinkEntryInv_comp_kinkEntry b t
  have h0 : (𝟙 (Cob3l.of (strand.smoothing t)) : _ ⟶ _) ≠ 0 := fun h => by
    have h2 := Cob3l.eq_one_or_neg_one_of_zsmul_eq_id exists_isDrawable_arcDiagram_two
      (n := 0) (b := 𝟙 (Cob3l.of (strand.smoothing t))) ((zero_smul ℤ _).trans h.symm)
    omega
  constructor
  · intro h
    rw [h, Limits.comp_zero] at h1
    exact h0 h1.symm
  · intro h
    rw [h, Limits.zero_comp] at h1
    exact h0 h1.symm

/-- **The chain map that removes a curl is a homotopy equivalence of degree `0`**: its entries
are those of a homotopy equivalence of degree `0` from the bracket of the oriented strand with
a curl to the bracket of the strand, for both curls and both directions of the strand. -/
theorem exists_localEquiv_kinkEntry (b a : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.kink b a) (OrientedTangleDiagram.strand a),
      E.entry = kinkEntry b :=
  let ⟨E, hE⟩ := exists_localEquiv_kink b (OrientedTangleDiagram.kink b a)
    (OrientedTangleDiagram.strand a) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- **The chain map that creates a curl is a homotopy equivalence of degree `0`.** -/
theorem exists_localEquiv_kinkEntryInv (b a : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.strand a) (OrientedTangleDiagram.kink b a),
      E.entry = kinkEntryInv b :=
  let ⟨E, hE⟩ := exists_localEquiv_kink_inv b (OrientedTangleDiagram.kink b a)
    (OrientedTangleDiagram.strand a) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-! ### The second Reidemeister move -/

/-- **The homotopy that contracts the circle of the bigon** (the morphism `h` of Figure 6 of
the source) has two entries: from the smoothing `10` with the circle to `00` the disk that caps
the circle off, and from `11` to the smoothing with the circle minus the disk that creates it,
the sign being that of the edge from `10` to `11`.  It has no entry from `01`, nor backwards
along its two entries. -/
theorem circleHomotopy_bigon :
    circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true]
        ![true, false] ![false, false] = Cob3l.homMk (Cobordism.disks _ _) ∧
      circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true]
        ![true, true] ![true, false] = -Cob3l.homMk (Cobordism.disks _ _) ∧
      circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true]
        ![false, true] ![false, false] = 0 ∧
      circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true]
        ![false, false] ![true, false] = 0 ∧
      circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true]
        ![true, false] ![true, true] = 0 :=
  ⟨(if_pos (Or.inl ⟨rfl, rfl⟩)).trans
      ((congrArg (· • _) cubeSign_bigon.1).trans (one_smul ℤ _)),
    (if_pos (Or.inr ⟨rfl, rfl⟩)).trans
      ((congrArg (· • _) cubeSign_bigon.2.2.2).trans (neg_one_zsmul _)),
    if_neg (by decide : ¬ (((![false, true] : Fin 2 → Bool) = ![true, false] ∧
      (![false, false] : Fin 2 → Bool) = ![false, false]) ∨
      ((![false, true] : Fin 2 → Bool) = ![true, true] ∧
        (![false, false] : Fin 2 → Bool) = ![true, false]))),
    if_neg (by decide : ¬ (((![false, false] : Fin 2 → Bool) = ![true, false] ∧
      (![true, false] : Fin 2 → Bool) = ![false, false]) ∨
      ((![false, false] : Fin 2 → Bool) = ![true, true] ∧
        (![true, false] : Fin 2 → Bool) = ![true, false]))),
    if_neg (by decide : ¬ (((![true, false] : Fin 2 → Bool) = ![true, false] ∧
      (![true, true] : Fin 2 → Bool) = ![false, false]) ∨
      ((![true, false] : Fin 2 → Bool) = ![true, true] ∧
        (![true, true] : Fin 2 → Bool) = ![true, false])))⟩

/-- **`G F = I`** (the relation `S`): passing one strand over the other and separating them
again is the identity of the two parallel strands. -/
theorem sum_bigonEntryInv_comp_bigonEntry (t : parallel.State) :
    ∑ s, bigonEntryInv t s ≫ bigonEntry s t = 𝟙 _ := by
  have h := congrFun (congrFun isMatReduction_bigon.inv_hom t) t
  simp only [Limits.zero_comp, Limits.comp_zero, sub_zero] at h
  exact (Mat_.comp_apply _ _ _ _).symm.trans (h.trans (Mat_.id_apply_self _ _))

/-- **`F G - I = -(d h + h d)`** (the relation `4Tu`): separating the strands and passing one
over the other again differs from the identity of the cube of the bigon by the homotopy that
contracts the circle. -/
theorem sum_bigonEntry_comp_bigonEntryInv (s s' : bigon.State) :
    ∑ t, bigonEntry s t ≫ bigonEntryInv t s' =
      (𝟙 (cubeSum bigon.smoothing) -
        cubeDiff bigon.cubeEdgeMap inferInstance ≫
          circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false]
            ![true, true] -
        circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false]
            ![true, true] ≫
          cubeDiff bigon.cubeEdgeMap inferInstance) s s' :=
  (Mat_.comp_apply _ _ _ _).symm.trans (congrFun (congrFun isMatReduction_bigon.hom_inv s) s')

set_option maxRecDepth 100000 in
/-- The disk that creates the circle of the bigon and the disk that caps it off make a sphere, so
that their composite is zero. -/
theorem disks_bigon_sphere :
    Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, true]) (bigon.smoothing ![true, false])) ≫
      Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, false])
        (bigon.smoothing ![false, false])) = 0 := by
  have h : 0 ∈ ((Cobordism.disks (bigon.smoothing ![true, true])
      (bigon.smoothing ![true, false])).compSearch (Cobordism.disks (bigon.smoothing ![true, false])
        (bigon.smoothing ![false, false]))).closed := by decide +kernel
  rw [Cob3l.homMk_comp, Cobordism.comp_eq_compSearch]
  exact Cob3l.homMk_eq_zero_of_sphere _ h

section Retract

variable {k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (X : (ι → Bool) → Smoothing k) (X' : (ι' → Bool) → Smoothing k) (lo : LinearOrder ι)
  {bot circ top : ι → Bool}

/-- The homotopy that contracts a circle squares to zero, if its two disks make a sphere. -/
theorem circleHomotopy_comp_self (hbc : bot ≠ circ) (hct : circ ≠ top) (hbt : bot ≠ top)
    (hX : Cob3l.homMk (Cobordism.disks (X top) (X circ)) ≫
      Cob3l.homMk (Cobordism.disks (X circ) (X bot)) = 0) :
    circleHomotopy X lo bot circ top ≫ circleHomotopy X lo bot circ top = 0 := by
  refine Mat_.hom_ext _ _ fun s t => ?_
  rw [circleHomotopy_eq_capCupMat, capCupMat_comp_apply _ hct]
  split_ifs with hs hs'
  · rw [capCupMat, if_neg (by simp [hbc, hbt]), Limits.comp_zero]
    rfl
  · subst hs'
    by_cases ht : t = bot
    · subst ht
      rw [capCupMat, if_pos (Or.inl ⟨rfl, rfl⟩), Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        hX, smul_zero, smul_zero]
      rfl
    · rw [capCupMat, if_neg (by simp [ht, hct]), Limits.comp_zero]
      rfl
  · rfl

/-- The homotopy that contracts a circle vanishes on the smoothings that are not contracted. -/
theorem circleHomotopy_comp_circleIdent (hct : circ ≠ top) (τ : (ι → Bool) → ι' → Bool)
    (ε : (ι → Bool) → ℤ) :
    circleHomotopy X lo bot circ top ≫ circleIdent X X' bot circ top τ ε = 0 := by
  refine Mat_.hom_ext _ _ fun s t => ?_
  rw [circleHomotopy_eq_capCupMat, capCupMat_comp_apply _ hct]
  split_ifs
  · rw [circleIdent, if_neg (by simp), Limits.comp_zero]
    rfl
  · rw [circleIdent, if_neg (by simp), Limits.comp_zero]
    rfl
  · rfl

/-- The homotopy that contracts a circle does not meet the smoothings that are not contracted. -/
theorem circleIdentInv_comp_circleHomotopy (hbc : bot ≠ circ) (τ : (ι → Bool) → ι' → Bool)
    (ε : (ι → Bool) → ℤ) :
    circleIdentInv X X' bot circ top τ ε ≫ circleHomotopy X lo bot circ top = 0 := by
  refine Mat_.hom_ext _ _ fun s t => ?_
  rw [circleHomotopy_eq_capCupMat, comp_capCupMat_apply _ hbc]
  split_ifs
  · rw [circleIdentInv, if_neg (by simp), Limits.zero_comp]
    rfl
  · rw [circleIdentInv, if_neg (by simp), Limits.zero_comp]
    rfl
  · rfl

end Retract

/-- **The bracket of the parallel strands is a strong deformation retract** of that of the bigon
(Remark 4.2 of the source): the homotopy `h` of the circle squares to zero, and `h F = 0` and
`G h = 0`. -/
theorem bigonEntry_retract_conditions :
    let h : cubeSum bigon.smoothing ⟶ cubeSum bigon.smoothing :=
      circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true]
    let G : cubeSum bigon.smoothing ⟶ cubeSum parallel.smoothing := bigonEntry
    let F : cubeSum parallel.smoothing ⟶ cubeSum bigon.smoothing := bigonEntryInv
    h ≫ h = 0 ∧ F ≫ h = 0 ∧ h ≫ G = 0 := by
  intro h G F
  have hbc : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by decide
  have hct : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by decide
  have hbt : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by decide
  have hh : h ≫ h = 0 := circleHomotopy_comp_self _ _ hbc hct hbt disks_bigon_sphere
  exact ⟨hh, TriangleFigureNine.reducedHom_comp_eq_zero hh
      (circleIdentInv_comp_circleHomotopy _ _ _ hbc _ _),
    TriangleFigureNine.comp_reducedHom_eq_zero hh (circleHomotopy_comp_circleIdent _ _ _ hct _ _)⟩

/-- **`G d = 0`**: the chain map that separates the strands kills the differential of the cube
of the bigon. -/
theorem sum_cubeEdge_comp_bigonEntry (s : bigon.State) (t : parallel.State) :
    ∑ s', cubeEdge bigon.cubeEdgeMap inferInstance s s' ≫ bigonEntry s' t = 0 := by
  have h := congrFun (congrFun isMatReduction_bigon.comm_hom s) t
  refine (Mat_.comp_apply _ _ _ _).symm.trans (h.trans ((Mat_.comp_apply _ _ _ _).trans
    (Finset.sum_eq_zero fun t' _ => ?_)))
  have : IsEmpty parallel.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have h0 : cubeDiff parallel.cubeEdgeMap inferInstance t' t = 0 :=
    cubeEdge_eq_zero _ _ (not_isCubeEdge_of_isEmpty t' t)
  rw [h0, Limits.comp_zero]

/-- **`d F = 0`**: the chain map that passes one strand over the other is killed by the
differential of the cube of the bigon. -/
theorem sum_bigonEntryInv_comp_cubeEdge (t : parallel.State) (s' : bigon.State) :
    ∑ s, bigonEntryInv t s ≫ cubeEdge bigon.cubeEdgeMap inferInstance s s' = 0 := by
  have h := congrFun (congrFun isMatReduction_bigon.comm_inv t) s'
  refine (Mat_.comp_apply _ _ _ _).symm.trans (h.symm.trans ((Mat_.comp_apply _ _ _ _).trans
    (Finset.sum_eq_zero fun t' _ => ?_)))
  have : IsEmpty parallel.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have h0 : cubeDiff parallel.cubeEdgeMap inferInstance t t' = 0 :=
    cubeEdge_eq_zero _ _ (not_isCubeEdge_of_isEmpty t t')
  rw [h0, Limits.zero_comp]

/-- The chain map that separates the strands is the product cobordism on the smoothing `01` of
the bigon, the one that is the pair of parallel strands. -/
theorem bigonEntry_false_true (t : parallel.State) :
    bigonEntry ![false, true] t = Cob3l.homMk (Cobordism.disks _ _) :=
  (reducedHom_circleHomotopy_zero_apply_of_ne (X := bigon.smoothing) (Y := parallel.smoothing)
    inferInstance _ _ _ (by decide : (![true, false] : Fin 2 → Bool) ≠ ![true, true])
    (by decide : (![false, true] : Fin 2 → Bool) ≠ ![true, false])
    (by decide : (![false, true] : Fin 2 → Bool) ≠ ![true, true]) t).trans
    ((circleIdent_apply _ _ (by decide : ¬ ((![false, true] : Fin 2 → Bool) = ![false, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, true])) (funext fun i => Fin.elim0 i)).trans
      (one_smul ℤ _))

/-- The chain map that separates the strands has no entry from the smoothing `00` of the
bigon. -/
theorem bigonEntry_false_false (t : parallel.State) : bigonEntry ![false, false] t = 0 :=
  (reducedHom_circleHomotopy_zero_apply_of_ne (X := bigon.smoothing) (Y := parallel.smoothing)
    inferInstance _ _ _ (by decide : (![true, false] : Fin 2 → Bool) ≠ ![true, true])
    (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false])
    (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, true]) t).trans
    (circleIdent_apply_of_contracted _ _ _ (Or.inl rfl))

/-- **The entry of the chain map that separates the strands at the smoothing with the circle**:
minus the cobordism made of disks, a disk that caps the circle off and a saddle between the
two arcs. -/
theorem bigonEntry_true_false (t : parallel.State) :
    bigonEntry ![true, false] t = -Cob3l.homMk (Cobordism.disks _ _) := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  refine (reducedHom_circleHomotopy_zero_apply_circ (X := bigon.smoothing)
    (Y := parallel.smoothing) inferInstance _ _ _
    (by decide : (![true, false] : Fin 2 → Bool) ≠ ![true, true]) _).trans ?_
  have hJ : circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![true, false] ![] = 0 :=
    circleIdent_apply_of_contracted _ _ _ (Or.inr (Or.inl rfl))
  have h1 : cubeDiff bigon.cubeEdgeMap inferInstance ![false, false] ![false, true] =
      Cob3l.homMk (bigon.cubeCob ![false, false] ![false, true]) :=
    (cubeEdge_eq _ _ (by decide : IsCubeEdge (![false, false] : Fin 2 → Bool)
      ![false, true])).trans ((congrArg (· • _) cubeSign_bigon.2.1).trans (one_smul ℤ _))
  have h2 : circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![false, true] ![] =
      Cob3l.homMk (Cobordism.disks _ _) :=
    (circleIdent_apply _ _ (by decide : ¬ ((![false, true] : Fin 2 → Bool) =
      ![false, false] ∨ (![false, true] : Fin 2 → Bool) = ![true, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, true])) rfl).trans (one_smul ℤ _)
  have hsum : (cubeDiff bigon.cubeEdgeMap inferInstance ≫
      circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
        ![true, true] (fun _ => ![]) fun _ => 1) ![false, false] ![] =
      Cob3l.homMk (bigon.cubeCob ![false, false] ![false, true]) ≫
        Cob3l.homMk (Cobordism.disks _ _) := by
    refine (Mat_.comp_apply _ _ _ _).trans
      ((Finset.sum_eq_single (![false, true] : Fin 2 → Bool) ?_ ?_).trans ?_)
    · intro x _ hx
      exact (congrArg (_ ≫ ·) (circleIdent_apply_of_contracted _ _ _
        (bigon_contracted_of_ne x hx))).trans Limits.comp_zero
    · intro h
      exact absurd (Finset.mem_univ _) h
    · exact (congrArg (· ≫ _) h1).trans (congrArg (_ ≫ ·) h2)
  have hs : cubeSign (inferInstance : LinearOrder (Fin 2)) ![false, false] ![true, false] •
      Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, false])
        (bigon.smoothing ![false, false])) = Cob3l.homMk (Cobordism.disks _ _) :=
    (congrArg (· • _) cubeSign_bigon.1).trans (one_smul ℤ _)
  have hc : Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, false])
        (bigon.smoothing ![false, false])) ≫
      Cob3l.homMk (bigon.cubeCob ![false, false] ![false, true]) ≫
        Cob3l.homMk (Cobordism.disks (bigon.smoothing ![false, true])
          (parallel.smoothing ![])) =
      Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, false])
        (parallel.smoothing ![])) :=
    (congrArg (_ ≫ ·) (Cob3l.homMk_comp _ _)).trans ((Cob3l.homMk_comp _ _).trans
      (congrArg Cob3l.homMk ((congrArg (Cobordism.comp _)
        (Cobordism.comp_eq_compSearch _ _)).trans
          ((Cobordism.comp_eq_compSearch _ _).trans bigon_cap_comp_saddle))))
  exact (congrArg₂ (· - ·) hJ ((congrArg₂ (· ≫ ·) hs hsum).trans hc)).trans (zero_sub _)

/-- The chain map that separates the strands has no entry from the smoothing `11` of the
bigon. -/
theorem bigonEntry_true_true (t : parallel.State) : bigonEntry ![true, true] t = 0 := by
  refine (reducedHom_circleHomotopy_zero_apply_top (X := bigon.smoothing)
    (Y := parallel.smoothing) inferInstance _ _ _
    (by decide : (![true, false] : Fin 2 → Bool) ≠ ![true, true]) _).trans ?_
  have hJ : circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![true, true] t = 0 :=
    circleIdent_apply_of_contracted _ _ _ (Or.inr (Or.inr rfl))
  have hsum : (cubeDiff bigon.cubeEdgeMap inferInstance ≫
      circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
        ![true, true] (fun _ => ![]) fun _ => 1) ![true, false] t = 0 := by
    refine (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ => ?_)
    by_cases hx : x = ![false, true]
    · subst hx
      exact (congrArg (· ≫ _) (cubeEdge_eq_zero _ _
        (by decide : ¬ IsCubeEdge (![true, false] : Fin 2 → Bool) ![false, true]))).trans
        Limits.zero_comp
    · exact (congrArg (_ ≫ ·) (circleIdent_apply_of_contracted _ _ _
        (bigon_contracted_of_ne x hx))).trans Limits.comp_zero
  exact (congrArg₂ (· - ·) hJ ((congrArg (_ ≫ ·) hsum).trans Limits.comp_zero)).trans
    (sub_zero _)

/-- The chain map that passes one strand over the other is the product cobordism to the
smoothing `01` of the bigon. -/
theorem bigonEntryInv_false_true (t : parallel.State) :
    bigonEntryInv t ![false, true] = Cob3l.homMk (Cobordism.disks _ _) :=
  (reducedHom_zero_circleHomotopy_apply_of_ne (X := bigon.smoothing) (Y := parallel.smoothing)
    inferInstance _ _ _ (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false]) t
    (by decide : (![false, true] : Fin 2 → Bool) ≠ ![false, false])
    (by decide : (![false, true] : Fin 2 → Bool) ≠ ![true, false])).trans
    ((circleIdentInv_apply _ _ (by decide : ¬ ((![false, true] : Fin 2 → Bool) =
      ![false, false] ∨ (![false, true] : Fin 2 → Bool) = ![true, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, true])) (funext fun i => Fin.elim0 i)).trans
      (one_smul ℤ _))

/-- The chain map that passes one strand over the other has no entry to the smoothing `11` of
the bigon. -/
theorem bigonEntryInv_true_true (t : parallel.State) : bigonEntryInv t ![true, true] = 0 :=
  (reducedHom_zero_circleHomotopy_apply_of_ne (X := bigon.smoothing) (Y := parallel.smoothing)
    inferInstance _ _ _ (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false]) t
    (by decide : (![true, true] : Fin 2 → Bool) ≠ ![false, false])
    (by decide : (![true, true] : Fin 2 → Bool) ≠ ![true, false])).trans
    (circleIdentInv_apply_of_contracted _ _ _ (Or.inr (Or.inr rfl)))

/-- The chain map that passes one strand over the other has no entry to the smoothing `00` of
the bigon. -/
theorem bigonEntryInv_false_false (t : parallel.State) :
    bigonEntryInv t ![false, false] = 0 := by
  refine (reducedHom_zero_circleHomotopy_apply_bot (X := bigon.smoothing)
    (Y := parallel.smoothing) inferInstance _ _ _
    (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false]) t).trans ?_
  have hJ : circleIdentInv bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) t ![false, false] = 0 :=
    circleIdentInv_apply_of_contracted _ _ _ (Or.inl rfl)
  have hsum : (circleIdentInv bigon.smoothing parallel.smoothing ![false, false]
        ![true, false] ![true, true] (fun _ => ![]) (fun _ => 1) ≫
      cubeDiff bigon.cubeEdgeMap inferInstance) t ![true, false] = 0 := by
    refine (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun x _ => ?_)
    by_cases hx : x = ![false, true]
    · subst hx
      exact (congrArg (_ ≫ ·) (cubeEdge_eq_zero _ _
        (by decide : ¬ IsCubeEdge (![false, true] : Fin 2 → Bool) ![true, false]))).trans
        Limits.comp_zero
    · exact (congrArg (· ≫ _) (circleIdentInv_apply_of_contracted _ _ _
        (bigon_contracted_of_ne x hx))).trans Limits.zero_comp
  exact (congrArg₂ (· - ·) hJ ((congrArg (· ≫ _) hsum).trans Limits.zero_comp)).trans
    (sub_zero _)

/-- **The entry of the chain map that passes one strand over the other at the smoothing with
the circle**: the cobordism made of disks, a saddle between the two strands and a disk that
creates the circle; the sign `-1` of the edge from `10` to `11` cancels the sign of the
homotopy. -/
theorem bigonEntryInv_true_false (t : parallel.State) :
    bigonEntryInv t ![true, false] = Cob3l.homMk (Cobordism.disks _ _) := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  refine (reducedHom_zero_circleHomotopy_apply_circ (X := bigon.smoothing)
    (Y := parallel.smoothing) inferInstance _ _ _
    (by decide : (![false, false] : Fin 2 → Bool) ≠ ![true, false]) _).trans ?_
  have hJ : circleIdentInv bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![] ![true, false] = 0 :=
    circleIdentInv_apply_of_contracted _ _ _ (Or.inr (Or.inl rfl))
  have h1 : cubeDiff bigon.cubeEdgeMap inferInstance ![false, true] ![true, true] =
      Cob3l.homMk (bigon.cubeCob ![false, true] ![true, true]) :=
    (cubeEdge_eq _ _ (by decide : IsCubeEdge (![false, true] : Fin 2 → Bool)
      ![true, true])).trans ((congrArg (· • _) cubeSign_bigon.2.2.1).trans (one_smul ℤ _))
  have h2 : circleIdentInv bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) (fun _ => 1) ![] ![false, true] =
      Cob3l.homMk (Cobordism.disks _ _) :=
    (circleIdentInv_apply _ _ (by decide : ¬ ((![false, true] : Fin 2 → Bool) =
      ![false, false] ∨ (![false, true] : Fin 2 → Bool) = ![true, false] ∨
      (![false, true] : Fin 2 → Bool) = ![true, true])) rfl).trans (one_smul ℤ _)
  have hsum : (circleIdentInv bigon.smoothing parallel.smoothing ![false, false]
        ![true, false] ![true, true] (fun _ => ![]) (fun _ => 1) ≫
      cubeDiff bigon.cubeEdgeMap inferInstance) ![] ![true, true] =
      Cob3l.homMk (Cobordism.disks _ _) ≫
        Cob3l.homMk (bigon.cubeCob ![false, true] ![true, true]) := by
    refine (Mat_.comp_apply _ _ _ _).trans
      ((Finset.sum_eq_single (![false, true] : Fin 2 → Bool) ?_ ?_).trans ?_)
    · intro x _ hx
      exact (congrArg (· ≫ _) (circleIdentInv_apply_of_contracted _ _ _
        (bigon_contracted_of_ne x hx))).trans Limits.zero_comp
    · intro h
      exact absurd (Finset.mem_univ _) h
    · exact (congrArg (_ ≫ ·) h1).trans (congrArg (· ≫ _) h2)
  have hs : cubeSign (inferInstance : LinearOrder (Fin 2)) ![true, false] ![true, true] •
      Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, true])
        (bigon.smoothing ![true, false])) = -Cob3l.homMk (Cobordism.disks _ _) :=
    (congrArg (· • _) cubeSign_bigon.2.2.2).trans (neg_one_zsmul _)
  have hc : (Cob3l.homMk (Cobordism.disks (parallel.smoothing ![])
        (bigon.smoothing ![false, true])) ≫
      Cob3l.homMk (bigon.cubeCob ![false, true] ![true, true])) ≫
        Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, true])
          (bigon.smoothing ![true, false])) =
      Cob3l.homMk (Cobordism.disks (parallel.smoothing ![])
        (bigon.smoothing ![true, false])) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Cob3l.homMk_comp _ _)).trans
      ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk ((congrArg (Cobordism.comp _)
        (Cobordism.comp_eq_compSearch _ _)).trans
          ((Cobordism.comp_eq_compSearch _ _).trans bigon_saddle_comp_cup)))))
  exact (congrArg₂ (· - ·) hJ ((congrArg₂ (· ≫ ·) hsum hs).trans
    ((Preadditive.comp_neg _ _).trans (congrArg Neg.neg hc)))).trans
    ((zero_sub _).trans (neg_neg _))

/-- The two non-zero entries of each chain map of the second Reidemeister move are not zero,
and no integer multiple of them is: the classes of the cobordisms made of disks between the
smoothings `01` and `10` of the bigon and the parallel strands have no torsion. -/
theorem bigonEntry_ne_zero (t : parallel.State) :
    bigonEntry ![false, true] t ≠ 0 ∧ bigonEntry ![true, false] t ≠ 0 ∧
      bigonEntryInv t ![false, true] ≠ 0 ∧ bigonEntryInv t ![true, false] ≠ 0 := by
  obtain rfl : t = ![] := funext fun i => Fin.elim0 i
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero (eq_zero_of_zsmul_homMk_disks_bigon_01 ((one_smul ℤ _).trans
      ((bigonEntry_false_true _).symm.trans h)))
  · exact one_ne_zero (eq_zero_of_zsmul_homMk_disks_bigon_10 ((one_smul ℤ _).trans
      (neg_eq_zero.1 ((bigonEntry_true_false _).symm.trans h))))
  · exact one_ne_zero (eq_zero_of_zsmul_homMk_disks_parallel_01 ((one_smul ℤ _).trans
      ((bigonEntryInv_false_true _).symm.trans h)))
  · exact one_ne_zero (eq_zero_of_zsmul_homMk_disks_parallel_10 ((one_smul ℤ _).trans
      ((bigonEntryInv_true_false _).symm.trans h)))

/-- **The chain map that separates two strands is a homotopy equivalence of degree `0`**: its
entries are those of a homotopy equivalence of degree `0` from the bracket of the oriented
bigon to the bracket of the parallel strands, for all directions of the two strands. -/
theorem exists_localEquiv_bigonEntry (a c : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.bigon a c) (OrientedTangleDiagram.parallel a c),
      E.entry = bigonEntry :=
  let ⟨E, hE⟩ := exists_localEquiv_bigon (OrientedTangleDiagram.bigon a c)
    (OrientedTangleDiagram.parallel a c) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- **The chain map that passes one strand over another is a homotopy equivalence of degree
`0`.** -/
theorem exists_localEquiv_bigonEntryInv (a c : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.parallel a c) (OrientedTangleDiagram.bigon a c),
      E.entry = bigonEntryInv :=
  let ⟨E, hE⟩ := exists_localEquiv_bigon_inv (OrientedTangleDiagram.bigon a c)
    (OrientedTangleDiagram.parallel a c) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-! ### The third Reidemeister move -/

/-- **The smoothings that the homotopies of the third Reidemeister move contract**, for three
strands at the heights `0`, `1`, `2`: the circle is in the smoothing `010` of either triangle,
contracted together with `000` and `110`.  The identification of the five other smoothings
exchanges the first two crossings where the third is `1`-smoothed, so that it exchanges `011`
and `101` and fixes `100`, `001` and `111`; it carries the sign `-1` at `111` only. -/
theorem triangleIdent_one :
    triangleCircle (triangle 1).oddOver = ![false, true, false] ∧
      triangleEdge (triangle 1).oddOver false = ![false, false, false] ∧
      triangleEdge (triangle 1).oddOver true = ![true, true, false] ∧
      (∀ a, triangleIdent (triangle 1).oddOver a = if a 2 then ![a 1, a 0, a 2] else a) ∧
      ∀ a, triangleSign (triangle 1).oddOver a = if a = ![true, true, true] then -1 else 1 :=
  triangle_one_vertices

set_option maxRecDepth 20000 in
/-- **`G F = I - d h - h d`**: moving a strand across the crossing of the other two and back
differs from the identity of the cube of the triangle by the homotopy that contracts the
circle, for every order of the heights of the three strands. -/
theorem sum_triangleEntry_comp_triangleEntryInv (h : Equiv.Perm (Fin 3))
    (s s' : (triangle h).State) :
    ∑ t, triangleEntry h s t ≫ triangleEntryInv h t s' =
      (𝟙 (cubeSum (triangle h).smoothing) -
        cubeDiff (triangle h).cubeEdgeMap inferInstance ≫
          circleHomotopy (triangle h).smoothing inferInstance
            (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
            (triangleEdge (triangle h).oddOver true) -
        circleHomotopy (triangle h).smoothing inferInstance
            (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
            (triangleEdge (triangle h).oddOver true) ≫
          cubeDiff (triangle h).cubeEdgeMap inferInstance) s s' := by
  rw [triangleEntry_eq]
  exact (Mat_.comp_apply _ _ _ _).symm.trans
    (congrFun (congrFun (isMatReduction_triangle h).hom_inv s) s')

set_option maxRecDepth 20000 in
/-- **`F G = I - d' h' - h' d'`**: the same on the other side of the move. -/
theorem sum_triangleEntryInv_comp_triangleEntry (h : Equiv.Perm (Fin 3))
    (t t' : (triangle' h).State) :
    ∑ s, triangleEntryInv h t s ≫ triangleEntry h s t' =
      (𝟙 (cubeSum (triangle' h).smoothing) -
        cubeDiff (triangle' h).cubeEdgeMap inferInstance ≫
          circleHomotopy (triangle' h).smoothing inferInstance
            (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
            (triangleEdge (triangle h).oddOver true) -
        circleHomotopy (triangle' h).smoothing inferInstance
            (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
            (triangleEdge (triangle h).oddOver true) ≫
          cubeDiff (triangle' h).cubeEdgeMap inferInstance) t t' := by
  rw [triangleEntry_eq]
  exact (Mat_.comp_apply _ _ _ _).symm.trans
    (congrFun (congrFun (isMatReduction_triangle h).inv_hom t) t')

set_option maxRecDepth 20000 in
/-- **The chain map of the third Reidemeister move commutes with the differentials** of the
cubes of the two triangles, for every order of the heights of the three strands. -/
theorem sum_cubeEdge_comp_triangleEntry (h : Equiv.Perm (Fin 3)) (s : (triangle h).State)
    (t : (triangle' h).State) :
    ∑ s', cubeEdge (triangle h).cubeEdgeMap inferInstance s s' ≫ triangleEntry h s' t =
      ∑ t', triangleEntry h s t' ≫ cubeEdge (triangle' h).cubeEdgeMap inferInstance t' t := by
  rw [triangleEntry_eq]
  exact (Mat_.comp_apply _ _ _ _).symm.trans
    ((congrFun (congrFun (isMatReduction_triangle h).comm_hom s) t).trans
      (Mat_.comp_apply _ _ _ _))

set_option maxRecDepth 20000 in
/-- The chain map of the third Reidemeister move backwards commutes with the differentials. -/
theorem sum_cubeEdge_comp_triangleEntryInv (h : Equiv.Perm (Fin 3))
    (t : (triangle' h).State) (s : (triangle h).State) :
    ∑ t', cubeEdge (triangle' h).cubeEdgeMap inferInstance t t' ≫ triangleEntryInv h t' s =
      ∑ s', triangleEntryInv h t s' ≫ cubeEdge (triangle h).cubeEdgeMap inferInstance s' s :=
  (Mat_.comp_apply _ _ _ _).symm.trans
    ((congrFun (congrFun (isMatReduction_triangle h).comm_inv t) s).trans
      (Mat_.comp_apply _ _ _ _))

/-- **The chain map of the third Reidemeister move at the smoothing `111`**, for three strands
at the heights `0`, `1`, `2`: the smoothings `111` of the two triangles are the same picture,
and the entry between them is minus the cobordism made of disks, the product cobordism. -/
theorem triangleEntry_one_top :
    triangleEntry 1 ![true, true, true] ![true, true, true] =
      -Cob3l.homMk (Cobordism.disks _ _) := by
  rw [triangleEntry_eq]
  refine (reducedHom_circleHomotopy_apply_of_ne (X := (triangle 1).smoothing)
    (Y := (triangle' 1).smoothing) inferInstance inferInstance _ _ _
    triangle_one_ne.1 triangle_one_ne.2
    (?_ : (![true, true, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)
    (?_ : (![true, true, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver true)
    (?_ : (![true, true, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver false)
    (?_ : (![true, true, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)).trans ?_
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · refine (circleIdent_apply _ _ (?_ : ¬ ((![true, true, true] : Fin 3 → Bool) =
        triangleEdge (triangle 1).oddOver false ∨
        (![true, true, true] : Fin 3 → Bool) = triangleCircle (triangle 1).oddOver ∨
        (![true, true, true] : Fin 3 → Bool) = triangleEdge (triangle 1).oddOver true))
      (?_ : (![true, true, true] : Fin 3 → Bool) =
        triangleIdent (triangle 1).oddOver ![true, true, true])).trans ?_
    · rw [triangle_one_oddOver.1]; decide
    · rw [triangle_one_oddOver.1]; decide
    · have hs : triangleSign (triangle 1).oddOver ![true, true, true] = -1 := by
        rw [triangle_one_oddOver.1]; decide
      exact (congrArg (· • _) hs).trans (neg_one_zsmul _)

/-- **The chain map of the third Reidemeister move exchanges the smoothings `011` and `101`**,
for three strands at the heights `0`, `1`, `2`: the smoothing `011` of the first triangle and
the smoothing `101` of the second are the same picture, and the entry between them is the
cobordism made of disks, with the sign `+1`. -/
theorem triangleEntry_one_swap :
    triangleEntry 1 ![false, true, true] ![true, false, true] =
      Cob3l.homMk (Cobordism.disks _ _) := by
  rw [triangleEntry_eq]
  refine (reducedHom_circleHomotopy_apply_of_ne (X := (triangle 1).smoothing)
    (Y := (triangle' 1).smoothing) inferInstance inferInstance _ _ _
    triangle_one_ne.1 triangle_one_ne.2
    (?_ : (![false, true, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)
    (?_ : (![false, true, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver true)
    (?_ : (![true, false, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver false)
    (?_ : (![true, false, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)).trans ?_
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · refine (circleIdent_apply _ _ (?_ : ¬ ((![false, true, true] : Fin 3 → Bool) =
        triangleEdge (triangle 1).oddOver false ∨
        (![false, true, true] : Fin 3 → Bool) = triangleCircle (triangle 1).oddOver ∨
        (![false, true, true] : Fin 3 → Bool) = triangleEdge (triangle 1).oddOver true))
      (?_ : (![true, false, true] : Fin 3 → Bool) =
        triangleIdent (triangle 1).oddOver ![false, true, true])).trans ?_
    · rw [triangle_one_oddOver.1]; decide
    · rw [triangle_one_oddOver.1]; decide
    · have hs : triangleSign (triangle 1).oddOver ![false, true, true] = 1 := by
        rw [triangle_one_oddOver.1]; decide
      exact (congrArg (· • _) hs).trans (one_smul ℤ _)

/-- The chain map of the third Reidemeister move has no entry from the smoothing `011` of the
first triangle to the smoothing `011` of the second, for three strands at the heights `0`,
`1`, `2`: these two smoothings are different pictures. -/
theorem triangleEntry_one_eq_zero :
    triangleEntry 1 ![false, true, true] ![false, true, true] = 0 := by
  rw [triangleEntry_eq]
  refine (reducedHom_circleHomotopy_apply_of_ne (X := (triangle 1).smoothing)
    (Y := (triangle' 1).smoothing) inferInstance inferInstance _ _ _
    triangle_one_ne.1 triangle_one_ne.2
    (?_ : (![false, true, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)
    (?_ : (![false, true, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver true)
    (?_ : (![false, true, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver false)
    (?_ : (![false, true, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)).trans ?_
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · refine circleIdent_apply_of_ne _ _ _ (?_ : (![false, true, true] : Fin 3 → Bool) ≠
      triangleIdent (triangle 1).oddOver ![false, true, true])
    rw [triangle_one_oddOver.1]; decide

/-- **The chain map of the third Reidemeister move backwards at the smoothing `111`**, for
three strands at the heights `0`, `1`, `2`: minus the cobordism made of disks. -/
theorem triangleEntryInv_one_top :
    triangleEntryInv 1 ![true, true, true] ![true, true, true] =
      -Cob3l.homMk (Cobordism.disks _ _) := by
  refine (reducedHom_circleHomotopy_apply_of_ne (X := (triangle' 1).smoothing)
    (Y := (triangle 1).smoothing) inferInstance inferInstance _ _ _
    triangle_one_ne.1 triangle_one_ne.2
    (?_ : (![true, true, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)
    (?_ : (![true, true, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver true)
    (?_ : (![true, true, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver false)
    (?_ : (![true, true, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)).trans ?_
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · refine (circleIdentInv_apply _ _ (?_ : ¬ ((![true, true, true] : Fin 3 → Bool) =
        triangleEdge (triangle 1).oddOver false ∨
        (![true, true, true] : Fin 3 → Bool) = triangleCircle (triangle 1).oddOver ∨
        (![true, true, true] : Fin 3 → Bool) = triangleEdge (triangle 1).oddOver true))
      (?_ : (![true, true, true] : Fin 3 → Bool) =
        triangleIdent (triangle 1).oddOver ![true, true, true])).trans ?_
    · rw [triangle_one_oddOver.1]; decide
    · rw [triangle_one_oddOver.1]; decide
    · have hs : triangleSign (triangle 1).oddOver ![true, true, true] = -1 := by
        rw [triangle_one_oddOver.1]; decide
      exact (congrArg (· • _) hs).trans (neg_one_zsmul _)

/-- The chain map of the third Reidemeister move backwards carries the smoothing `101` of the
second triangle to the smoothing `011` of the first, by the cobordism made of disks with the
sign `+1`, for three strands at the heights `0`, `1`, `2`. -/
theorem triangleEntryInv_one_swap :
    triangleEntryInv 1 ![true, false, true] ![false, true, true] =
      Cob3l.homMk (Cobordism.disks _ _) := by
  refine (reducedHom_circleHomotopy_apply_of_ne (X := (triangle' 1).smoothing)
    (Y := (triangle 1).smoothing) inferInstance inferInstance _ _ _
    triangle_one_ne.1 triangle_one_ne.2
    (?_ : (![true, false, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)
    (?_ : (![true, false, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver true)
    (?_ : (![false, true, true] : Fin 3 → Bool) ≠ triangleEdge (triangle 1).oddOver false)
    (?_ : (![false, true, true] : Fin 3 → Bool) ≠ triangleCircle (triangle 1).oddOver)).trans ?_
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · rw [triangle_one_oddOver.1]; decide
  · refine (circleIdentInv_apply _ _ (?_ : ¬ ((![false, true, true] : Fin 3 → Bool) =
        triangleEdge (triangle 1).oddOver false ∨
        (![false, true, true] : Fin 3 → Bool) = triangleCircle (triangle 1).oddOver ∨
        (![false, true, true] : Fin 3 → Bool) = triangleEdge (triangle 1).oddOver true))
      (?_ : (![true, false, true] : Fin 3 → Bool) =
        triangleIdent (triangle 1).oddOver ![false, true, true])).trans ?_
    · rw [triangle_one_oddOver.1]; decide
    · rw [triangle_one_oddOver.1]; decide
    · have hs : triangleSign (triangle 1).oddOver ![false, true, true] = 1 := by
        rw [triangle_one_oddOver.1]; decide
      exact (congrArg (· • _) hs).trans (one_smul ℤ _)

/-- The entries of the chain maps of the third Reidemeister move between the smoothings `111`
are not zero, for three strands at the heights `0`, `1`, `2`. -/
theorem triangleEntry_one_top_ne_zero :
    triangleEntry 1 ![true, true, true] ![true, true, true] ≠ 0 ∧
      triangleEntryInv 1 ![true, true, true] ![true, true, true] ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero (eq_zero_of_zsmul_homMk_disks_triangle ((one_smul ℤ _).trans
      (neg_eq_zero.1 (triangleEntry_one_top.symm.trans h))))
  · exact one_ne_zero (eq_zero_of_zsmul_homMk_disks_triangle' ((one_smul ℤ _).trans
      (neg_eq_zero.1 (triangleEntryInv_one_top.symm.trans h))))

/-- **The chain map of the third Reidemeister move is a homotopy equivalence of degree `0`**:
its entries are those of a homotopy equivalence of degree `0` from the bracket of the oriented
triangle to the bracket of the triangle after the move, for every order of the heights and all
directions of the three strands. -/
theorem exists_localEquiv_triangleEntry (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.triangle h a b c)
        (OrientedTangleDiagram.triangle' h a b c),
      E.entry = triangleEntry h :=
  let ⟨E, hE⟩ := exists_localEquiv_triangle h (OrientedTangleDiagram.triangle h a b c)
    (OrientedTangleDiagram.triangle' h a b c) rfl rfl
  ⟨E, eq_of_heq hE⟩

/-- **The chain map of the third Reidemeister move backwards is a homotopy equivalence of
degree `0`.** -/
theorem exists_localEquiv_triangleEntryInv (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    ∃ E : LocalEquiv (OrientedTangleDiagram.triangle' h a b c)
        (OrientedTangleDiagram.triangle h a b c),
      E.entry = triangleEntryInv h :=
  let ⟨E, hE⟩ := exists_localEquiv_triangle_inv h (OrientedTangleDiagram.triangle h a b c)
    (OrientedTangleDiagram.triangle' h a b c) rfl rfl
  ⟨E, eq_of_heq hE⟩

set_option maxRecDepth 20000 in
/-- **The monkey saddle of Figure 9 of the source**, forwards: between the smoothings with a
circle the entry is minus the cobordism made of disks, a cap and a cup on the two circles and
one disk bounded by the six ends. -/
theorem triangleEntry_one_circle :
    triangleEntry 1 ![false, true, false] ![false, true, false] =
      -Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing ![false, true, false])
        ((triangle' 1).smoothing ![false, true, false])) := by
  obtain ⟨hcirc, hbot, htop, hid, hsign⟩ := triangle_one_vertices
  rw [triangleEntry_eq]
  rw [hcirc, hbot, htop]
  exact (reducedHom_circleIdent_apply_circle (X := (triangle 1).smoothing)
    (Y := (triangle' 1).smoothing) _ _ hid hsign).trans (congrArg Neg.neg triangle_circle_path)

set_option maxRecDepth 20000 in
/-- **The monkey saddle of Figure 9 of the source**, backwards: between the smoothings with a
circle the entry is minus the cobordism made of disks, a cap and a cup on the two circles and
one disk bounded by the six ends. -/
theorem triangleEntryInv_one_circle :
    triangleEntryInv 1 ![false, true, false] ![false, true, false] =
      -Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing ![false, true, false])
        ((triangle 1).smoothing ![false, true, false])) := by
  obtain ⟨hcirc, hbot, htop, hid, hsign⟩ := triangle_one_vertices
  unfold triangleEntryInv
  rw [hcirc, hbot, htop]
  exact (reducedHom_circleIdentInv_apply_circle (X := (triangle' 1).smoothing)
    (Y := (triangle 1).smoothing) _ _ hid hsign).trans (congrArg Neg.neg triangle'_circle_path)

/-- **The monkey saddle of Figure 9**: for three strands at the heights `0`, `1`, `2` the entry
between the smoothings `010` with a circle is minus a cap and a cup on the two circles and a
disk bounded by the six ends, in both directions. -/
theorem triangleEntry_one_monkeySaddle :
    triangleEntry 1 ![false, true, false] ![false, true, false] =
        -Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing ![false, true, false])
          ((triangle' 1).smoothing ![false, true, false])) ∧
      triangleEntryInv 1 ![false, true, false] ![false, true, false] =
        -Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing ![false, true, false])
          ((triangle 1).smoothing ![false, true, false])) :=
  ⟨triangleEntry_one_circle, triangleEntryInv_one_circle⟩

/-- The monkey saddle entries of the two maps are not zero. -/
theorem triangleEntry_one_monkeySaddle_ne_zero :
    triangleEntry 1 ![false, true, false] ![false, true, false] ≠ 0 ∧
      triangleEntryInv 1 ![false, true, false] ![false, true, false] ≠ 0 :=
  ⟨fun h => one_ne_zero (eq_zero_of_zsmul_homMk_disks_triangle_circle ((one_smul ℤ _).trans
      (neg_eq_zero.1 (triangleEntry_one_circle.symm.trans h)))),
    fun h => one_ne_zero (eq_zero_of_zsmul_homMk_disks_triangle'_circle ((one_smul ℤ _).trans
      (neg_eq_zero.1 (triangleEntryInv_one_circle.symm.trans h))))⟩

/-- **The chain map of the third Reidemeister move is the only one up to sign and homotopy**:
for every order of the heights and all directions of the strands, every homotopy equivalence of
degree `0` from the bracket of the triangle to the bracket of the triangle after the move is
homotopic to the map with the entries `triangleEntry h` or to its negative. -/
theorem eq_or_eq_neg_triangleEntry (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (E : LocalEquiv (OrientedTangleDiagram.triangle h a b c)
      (OrientedTangleDiagram.triangle' h a b c))
    (so : LinearOrder (OrientedTangleDiagram.triangle h a b c).State)
    (so' : LinearOrder (OrientedTangleDiagram.triangle' h a b c).State) :
    (KomH.quotient _).map (bracketHom _ _ so so' E.entry) =
        (KomH.quotient _).map (bracketHom _ _ so so' (triangleEntry h)) ∨
      (KomH.quotient _).map (bracketHom _ _ so so' E.entry) =
        -(KomH.quotient _).map (bracketHom _ _ so so' (triangleEntry h)) := by
  obtain ⟨F, hF⟩ := exists_localEquiv_triangleEntry h a b c
  rw [← hF]
  exact map_bracketHom_eq_or_eq_neg_of_triangle h rfl rfl so so' E.degree
    (E.isIso_bracketHom so so') F.degree (F.isIso_bracketHom so so')

/-- **The chain map of the third Reidemeister move backwards is the only one up to sign and
homotopy.** -/
theorem eq_or_eq_neg_triangleEntryInv (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (E : LocalEquiv (OrientedTangleDiagram.triangle' h a b c)
      (OrientedTangleDiagram.triangle h a b c))
    (so' : LinearOrder (OrientedTangleDiagram.triangle' h a b c).State)
    (so : LinearOrder (OrientedTangleDiagram.triangle h a b c).State) :
    (KomH.quotient _).map (bracketHom _ _ so' so E.entry) =
        (KomH.quotient _).map (bracketHom _ _ so' so (triangleEntryInv h)) ∨
      (KomH.quotient _).map (bracketHom _ _ so' so E.entry) =
        -(KomH.quotient _).map (bracketHom _ _ so' so (triangleEntryInv h)) := by
  obtain ⟨F, hF⟩ := exists_localEquiv_triangleEntryInv h a b c
  rw [← hF]
  exact map_bracketHom_eq_or_eq_neg_of_triangle' h rfl rfl so so' E.degree
    (E.isIso_bracketHom so' so) F.degree (F.isIso_bracketHom so' so)

/-- **All arrows of the third Reidemeister move**, forwards and backwards, for three strands at
the heights `0`, `1`, `2`: between four pairs of smoothings the entry is minus the cobordism made
of disks, between six further pairs it is that cobordism, and every other entry is zero. -/
theorem triangleEntry_one_arrows (s t : Fin 3 → Bool) :
    let c : ℤ :=
      if (s, t) ∈ [
          (![true, true, true], ![true, true, true]),
          (![false, true, false], ![true, false, false]),
          (![false, true, false], ![false, false, true]),
          (![false, true, false], ![false, true, false])] then -1
      else if (s, t) ∈ [
            (![true, false, false], ![true, false, false]),
            (![true, false, false], ![false, true, false]),
            (![false, false, true], ![false, false, true]),
            (![false, true, true], ![true, false, true]),
            (![true, false, true], ![false, true, true]),
            (![true, true, false], ![true, false, true])] then 1
      else 0
    triangleEntry 1 s t =
        c • Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing s) ((triangle' 1).smoothing t)) ∧
      triangleEntryInv 1 s t =
        c • Cob3l.homMk
          (Cobordism.disks ((triangle' 1).smoothing s) ((triangle 1).smoothing t)) := by
  intro c
  have hc : c = triangleFigureSign s t := by
    revert s t
    decide
  exact ⟨hc ▸ triangleEntry_one_apply s t, hc ▸ triangleEntryInv_one_apply s t⟩

/-- **The side conditions of the retracts** used for the third move, at every order of the
heights: the homotopies of the circles on the two sides square to zero, and the chain map of the
move vanishes after the one and before the other. -/
theorem triangleEntry_retract_conditions (h : Equiv.Perm (Fin 3)) :
    let o : Fin 3 → Bool := (triangle h).oddOver
    let k : cubeSum (triangle h).smoothing ⟶ cubeSum (triangle h).smoothing :=
      TriangleEntryValues.contraction o (triangle h).smoothing
    let k' : cubeSum (triangle' h).smoothing ⟶ cubeSum (triangle' h).smoothing :=
      TriangleEntryValues.contraction o (triangle' h).smoothing
    let F : cubeSum (triangle h).smoothing ⟶ cubeSum (triangle' h).smoothing := triangleEntry h
    k ≫ k = 0 ∧ k' ≫ k' = 0 ∧ k ≫ F = 0 ∧ F ≫ k' = 0 :=
  triangleEntry_sideConditions h

/-! ### The cones of the third move -/

/-- **The crossing of the cut**: the strand that is not at it lies above or below both strands
that cross there, for every order of the heights. -/
theorem triangleCut_strand (h : Equiv.Perm (Fin 3)) :
    h (![2, 1, 0] (triangleCut h)) ≠ 1 := by
  revert h
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
/-- The models of the cones: five vertices without circles and with five different pairings,
each matched by exactly one vertex of the other cone. -/
theorem cone_models : ∀ o : Fin 3 → Bool, o 0 = o 1 ∨ o 1 = o 2 →
    (∀ a, IsConeVertex (triCubeL o).X (triangleApex o) a →
        Fintype.card ((triCubeL o).X a).Loop = 0 ∧
        (∀ a', IsConeVertex (triCubeL o).X (triangleApex o) a' →
          ((triCubeL o).X a).pair = ((triCubeL o).X a').pair → a = a') ∧
        ∃ b, IsConeVertex (triCubeR o).X (triangleApex o) b ∧
          ((triCubeL o).X a).pair = ((triCubeR o).X b).pair) ∧
      (Finset.univ.filter fun a => IsConeVertex (triCubeL o).X (triangleApex o) a).card = 5 := by
  decide +kernel

/-- **The five pictures of a cone**: for every order of the heights the smoothings left in the
cone of the first triangle are five, they have no circle, no two of them join the ends alike,
and each has a smoothing of the second cone that joins the ends as it does. -/
theorem triangle_cone_pictures (h : Equiv.Perm (Fin 3)) :
    let X : (Fin 3 → Bool) → Smoothing 6 := (triangle h).smoothing
    let Y : (Fin 3 → Bool) → Smoothing 6 := (triangle' h).smoothing
    let c := triangleCut h
    (∀ a, IsConeVertex X c a → Fintype.card (X a).Loop = 0 ∧
        (∀ a', IsConeVertex X c a' → (X a).pair = (X a').pair → a = a') ∧
        ∃ b, IsConeVertex Y c b ∧ (X a).pair = (Y b).pair) ∧
      (Finset.univ.filter fun a => IsConeVertex X c a).card = 5 := by
  intro X Y c
  have hX : ∀ a, (X a).pair = ((triCubeL (triangle h).oddOver).X a).pair ∧
      Fintype.card (X a).Loop = Fintype.card ((triCubeL (triangle h).oddOver).X a).Loop :=
    (triangle_isModel h).smoothing_shape
  have hY : ∀ a, (Y a).pair = ((triCubeR (triangle h).oddOver).X a).pair ∧
      Fintype.card (Y a).Loop = Fintype.card ((triCubeR (triangle h).oddOver).X a).Loop :=
    (triangle'_isModel h).smoothing_shape
  have hc : c = triangleApex (triangle h).oddOver := triangleCut_eq h
  obtain ⟨h1, h2⟩ := cone_models _ (triangle_oddOver_valid h)
  have eX : ∀ a, IsConeVertex X c a ↔
      IsConeVertex (triCubeL (triangle h).oddOver).X (triangleApex (triangle h).oddOver) a :=
    fun a => by rw [hc]; exact isConeVertex_congr hX _ a
  have eY : ∀ a, IsConeVertex Y c a ↔
      IsConeVertex (triCubeR (triangle h).oddOver).X (triangleApex (triangle h).oddOver) a :=
    fun a => by rw [hc]; exact isConeVertex_congr hY _ a
  refine ⟨fun a ha => ?_, (congrArg Finset.card
    (Finset.filter_congr fun a _ => eX a)).trans h2⟩
  obtain ⟨hl, hu, b, hb, hp⟩ := h1 a ((eX a).1 ha)
  exact ⟨(hX a).2.trans hl,
    fun a' ha' e => hu a' ((eX a').1 ha') ((hX a).1.symm.trans (e.trans (hX a').1)),
    b, (eY b).2 hb, (hX a).1.trans (hp.trans (hY b).1.symm)⟩

/-- With a homotopy that squares to zero, the morphism of Figure 8 out of a cone followed by the
one onto it is the identity of the cone. -/
theorem coneInclusion_comp_coneRetract (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) (hh : layerHomotopy X c ≫ layerHomotopy X c = 0)
    {a b : Fin 3 → Bool} (ha : IsConeVertex X c a) (hb : IsConeVertex X c b) :
    (coneInclusion X c D ≫ coneRetract X c D) a b = (𝟙 (cubeSum X) : _ ⟶ _) a b := by
  have hh₂ : ∀ M : cubeSum X ⟶ cubeSum X,
      layerHomotopy X c ≫ layerHomotopy X c ≫ M = 0 := fun M => by
    rw [← Category.assoc, hh, Limits.zero_comp]
  have h1 : ∀ M : cubeSum X ⟶ cubeSum X, (layerHomotopy X c ≫ M) a b = 0 := fun M => by
    rw [Mat_.comp_apply]
    exact Finset.sum_eq_zero fun (u : Fin 3 → Bool) _ =>
      (congrArg (· ≫ _) (if_neg (ha u).2)).trans Limits.zero_comp
  have h2 : ∀ M : cubeSum X ⟶ cubeSum X, (M ≫ layerHomotopy X c) a b = 0 := fun M => by
    rw [Mat_.comp_apply]
    exact Finset.sum_eq_zero fun (u : Fin 3 → Bool) _ =>
      (congrArg (_ ≫ ·) (if_neg (hb u).1)).trans Limits.comp_zero
  have e : (coneInclusion X c D ≫ coneRetract X c D) a b =
      ((𝟙 (cubeSum X) - D ≫ layerHomotopy X c) ≫
        (𝟙 (cubeSum X) - layerHomotopy X c ≫ D)) a b := by
    rw [Mat_.comp_apply, Mat_.comp_apply]
    exact Finset.sum_congr rfl fun (u : Fin 3 → Bool) _ => congrArg₂ (· ≫ ·)
      (coneInclusion_apply X c D ha u) (coneRetract_apply X c D u hb)
  have k : (𝟙 (cubeSum X) - D ≫ layerHomotopy X c) ≫ (𝟙 (cubeSum X) - layerHomotopy X c ≫ D) =
      𝟙 (cubeSum X) - D ≫ layerHomotopy X c - layerHomotopy X c ≫ D := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, hh₂, Limits.comp_zero, sub_zero]
  rw [e, k, Mat_.sub_apply', Mat_.sub_apply', h1, h2, sub_zero, sub_zero]

/-- **The retracts of Lemma 4.5** on the two sides, for every order of the heights: `h₀ h₀ = 0`
for the homotopies of the layers with the bigons, and `G̃₀ F̃₀ = I` on the smaller cones. -/
theorem triangle_cone_retracts (h : Equiv.Perm (Fin 3)) :
    let X : (Fin 3 → Bool) → Smoothing 6 := (triangle h).smoothing
    let Y : (Fin 3 → Bool) → Smoothing 6 := (triangle' h).smoothing
    let c := triangleCut h
    let D : cubeSum X ⟶ cubeSum X := cubeDiff (triangle h).cubeEdgeMap inferInstance
    let D' : cubeSum Y ⟶ cubeSum Y := cubeDiff (triangle' h).cubeEdgeMap inferInstance
    (layerHomotopy X c ≫ layerHomotopy X c = 0 ∧
      ∀ a b, IsConeVertex X c a → IsConeVertex X c b →
        (coneInclusion X c D ≫ coneRetract X c D) a b = (𝟙 (cubeSum X) : _ ⟶ _) a b) ∧
    (layerHomotopy Y c ≫ layerHomotopy Y c = 0 ∧
      ∀ a b, IsConeVertex Y c a → IsConeVertex Y c b →
        (coneInclusion Y c D' ≫ coneRetract Y c D') a b = (𝟙 (cubeSum Y) : _ ⟶ _) a b) := by
  intro X Y c D D'
  obtain ⟨hk, hk', -, -⟩ := triangleEntry_sideConditions h
  have hX : layerHomotopy X c ≫ layerHomotopy X c = 0 := by
    rw [show layerHomotopy X c = _ from layerHomotopy_triangle h]
    exact hk
  have hY : layerHomotopy Y c ≫ layerHomotopy Y c = 0 := by
    rw [show layerHomotopy Y c = _ from layerHomotopy_triangle' h]
    exact hk'
  exact ⟨⟨hX, fun _ _ ha hb => coneInclusion_comp_coneRetract X c D hX ha hb⟩,
    ⟨hY, fun _ _ ha hb => coneInclusion_comp_coneRetract Y c D' hY ha hb⟩⟩

/-- **The chain map backwards is the composite of Figure 8 with the two triangles exchanged**, for
every order of the heights: `G̃₀` onto the cone of the second triangle, the identification of the
two cones by their pictures with the signs of Figure 9, and `F̃₀` out of the cone of the first
triangle. -/
theorem triangleEntryInv_eq_cones (h : Equiv.Perm (Fin 3)) (t : (triangle' h).State)
    (s : (triangle h).State) :
    let X : (Fin 3 → Bool) → Smoothing 6 := (triangle h).smoothing
    let Y : (Fin 3 → Bool) → Smoothing 6 := (triangle' h).smoothing
    let c := triangleCut h
    let D : cubeSum X ⟶ cubeSum X := cubeDiff (triangle h).cubeEdgeMap inferInstance
    let D' : cubeSum Y ⟶ cubeSum Y := cubeDiff (triangle' h).cubeEdgeMap inferInstance
    triangleEntryInv h t s = (coneRetract Y c D' ≫ coneIdent Y X c ≫ coneInclusion X c D) t s :=
  triangleEntryInv_eq h t s

/-- An entry between two smoothings outside the contracted states is read off the identification
in states. -/
theorem triangleEntry_outside (h : Equiv.Perm (Fin 3)) (o : Fin 3 → Bool)
    (ho : (triangle h).oddOver = o) {a b : Fin 3 → Bool} (z : ℤ)
    (hab : ¬ IsContractedState o a ∧ ¬ IsContractedState o b ∧ b = triangleIdent o a ∧
      triangleSign o a = z) :
    triangleEntry h a b =
      z • Cob3l.homMk (Cobordism.disks ((triangle h).smoothing a) ((triangle' h).smoothing b)) := by
  subst ho
  obtain ⟨ha, hb, hτ, hz⟩ := hab
  rw [triangleEntry_eq]
  refine (reducedHom_apply_of_row_col (X := fun s => Cob3l.of ((triangle h).smoothing s))
    (Y := fun s => Cob3l.of ((triangle' h).smoothing s)) _ _ _ _ _
    (fun u => if_neg fun k => ?_) fun u => if_neg fun k => ?_).trans ?_
  · rcases k with k | k
    · exact ha (Or.inr (Or.inl k.1))
    · exact ha (Or.inr (Or.inr k.1))
  · rcases k with k | k
    · exact hb (Or.inl k.2)
    · exact hb (Or.inr (Or.inl k.2))
  · exact (circleIdent_apply _ _ ha hτ).trans (congrArg (· • _) hz)

/-- **The second variant, with the middle strand at the first place**: for three strands at the
heights `1`, `0`, `2` the smoothing with a circle has the cut crossing `1`-smoothed.  The five
arrows between the cones carry `-1` in degree `2`, at `011` and `101`, and `1` below, the
smoothings `100` and `001` changing places. -/
theorem triangleEntry_second_variant :
    let h : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let D := fun a b : Fin 3 → Bool =>
      Cob3l.homMk (Cobordism.disks ((triangle h).smoothing a) ((triangle' h).smoothing b))
    triangleEntry h ![false, true, true] ![false, true, true] =
        (-1 : ℤ) • D ![false, true, true] ![false, true, true] ∧
      triangleEntry h ![true, false, true] ![true, false, true] =
        (-1 : ℤ) • D ![true, false, true] ![true, false, true] ∧
      triangleEntry h ![true, false, false] ![false, false, true] =
        (1 : ℤ) • D ![true, false, false] ![false, false, true] ∧
      triangleEntry h ![false, false, true] ![true, false, false] =
        (1 : ℤ) • D ![false, false, true] ![true, false, false] ∧
      triangleEntry h ![false, false, false] ![false, false, false] =
        (1 : ℤ) • D ![false, false, false] ![false, false, false] := by
  intro h D
  have ho : (triangle h).oddOver = ![false, true, true] := by
    change (![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] : Fin 3 → Bool) = _
    decide +kernel
  exact ⟨triangleEntry_outside h _ ho _ (by decide), triangleEntry_outside h _ ho _ (by decide),
    triangleEntry_outside h _ ho _ (by decide), triangleEntry_outside h _ ho _ (by decide),
    triangleEntry_outside h _ ho _ (by decide)⟩

/-- **The reverse order of the heights**: for three strands at the heights `2`, `1`, `0` the cut
crossing is the last one, `1`-smoothed at the circle; the arrows between the cones carry `-1` at
`011` and `110`, in degree `2`, and `1` below. -/
theorem triangleEntry_reversed :
    let h : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let D := fun a b : Fin 3 → Bool =>
      Cob3l.homMk (Cobordism.disks ((triangle h).smoothing a) ((triangle' h).smoothing b))
    triangleEntry h ![false, true, true] ![false, true, true] =
        (-1 : ℤ) • D ![false, true, true] ![false, true, true] ∧
      triangleEntry h ![true, true, false] ![true, true, false] =
        (-1 : ℤ) • D ![true, true, false] ![true, true, false] ∧
      triangleEntry h ![true, false, false] ![false, true, false] =
        (1 : ℤ) • D ![true, false, false] ![false, true, false] ∧
      triangleEntry h ![false, false, false] ![false, false, false] =
        (1 : ℤ) • D ![false, false, false] ![false, false, false] := by
  intro h D
  have ho : (triangle h).oddOver = ![false, false, false] := by
    change (![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] : Fin 3 → Bool) = _
    decide +kernel
  exact ⟨triangleEntry_outside h _ ho _ (by decide), triangleEntry_outside h _ ho _ (by decide),
    triangleEntry_outside h _ ho _ (by decide), triangleEntry_outside h _ ho _ (by decide)⟩

/-- **The cut at the second crossing, first variant**: for three strands at the heights `1`,
`2`, `0` the arrow at `111`, the highest degree, is minus the product cobordism, and the
reordering of the crossings puts `-1` also on the two exchanged arrows of degree `2`. -/
theorem triangleEntry_rotate :
    let D := fun a b : Fin 3 → Bool => Cob3l.homMk (Cobordism.disks
      ((triangle (finRotate 3)).smoothing a) ((triangle' (finRotate 3)).smoothing b))
    triangleEntry (finRotate 3) ![true, true, true] ![true, true, true] =
        (-1 : ℤ) • D ![true, true, true] ![true, true, true] ∧
      triangleEntry (finRotate 3) ![false, true, true] ![true, true, false] =
        (-1 : ℤ) • D ![false, true, true] ![true, true, false] ∧
      triangleEntry (finRotate 3) ![false, true, false] ![false, true, false] =
        (1 : ℤ) • D ![false, true, false] ![false, true, false] ∧
      D ![false, true, true] ![true, true, false] ≠ 0 := by
  intro D
  have ho : (triangle (finRotate 3)).oddOver = ![true, false, false] := by
    change (![decide (finRotate 3 0 < finRotate 3 1), decide (finRotate 3 0 < finRotate 3 2),
      decide (finRotate 3 1 < finRotate 3 2)] : Fin 3 → Bool) = _
    decide +kernel
  exact ⟨triangleEntry_outside _ _ ho _ (by decide), triangleEntry_outside _ _ ho _ (by decide),
    triangleEntry_outside _ _ ho _ (by decide),
    fun e => one_ne_zero (eq_zero_of_zsmul_homMk_disks_triangle_rotate ((one_smul ℤ _).trans e))⟩

set_option maxRecDepth 100000 in
/-- The pairs of models without circles and with equal arcs at the ends of the six arrows of
Figure 9 that carry a product cobordism. -/
theorem productArrow_models : ∀ p ∈ [
      ((![true, true, true] : Fin 3 → Bool), (![true, true, true] : Fin 3 → Bool)),
      (![false, true, true], ![true, false, true]), (![true, false, true], ![false, true, true]),
      (![true, true, false], ![true, false, true]), (![true, false, false], ![true, false, false]),
      (![false, false, true], ![false, false, true])],
    (triModelL p.1).pair = (triModelR p.2).pair ∧ Fintype.card (triModelL p.1).Loop = 0 ∧
      Fintype.card (triModelR p.2).Loop = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The product cobordisms of Figure 9**: for three strands at the heights `0`, `1`, `2` six
arrows join smoothings without circles with the same arcs, so that they are product cobordisms;
the one in degree `3` has the coefficient `-1`, the five in degrees `2` and `1` have `+1`. -/
theorem triangleEntry_one_productArrows :
    ∀ p ∈ [((![true, true, true] : Fin 3 → Bool), (![true, true, true] : Fin 3 → Bool), (-1 : ℤ)),
        (![false, true, true], ![true, false, true], 1),
        (![true, false, true], ![false, true, true], 1),
        (![true, true, false], ![true, false, true], 1),
        (![true, false, false], ![true, false, false], 1),
        (![false, false, true], ![false, false, true], 1)],
      ((triangle 1).smoothing p.1).pair = ((triangle' 1).smoothing p.2.1).pair ∧
        Fintype.card ((triangle 1).smoothing p.1).Loop = 0 ∧
        Fintype.card ((triangle' 1).smoothing p.2.1).Loop = 0 ∧
        triangleEntry 1 p.1 p.2.1 = p.2.2 • Cob3l.homMk
          (Cobordism.disks ((triangle 1).smoothing p.1) ((triangle' 1).smoothing p.2.1)) := by
  intro p hp
  have hz : triangleFigureSign p.1 p.2.1 = p.2.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨h1, h2, h3⟩ := productArrow_models (p.1, p.2.1)
    (List.mem_map_of_mem (f := fun q => (q.1, q.2.1)) hp)
  have hX := (triangle_isModel 1).smoothing_shape p.1
  have hY := (triangle'_isModel 1).smoothing_shape p.2.1
  rw [triangle_one_overState'] at hX
  rw [triangle'_one_overState'] at hY
  exact ⟨hX.1.trans (h1.trans hY.1.symm), hX.2.trans h2, hY.2.trans h3,
    hz ▸ triangleEntry_one_apply p.1 p.2.1⟩

/-- **The retract of the second variant, backwards**: for three strands at the heights `2`, `1`,
`0` the arrow of the chain map backwards between the two retracts `011` is minus the product
cobordism, which is not zero. -/
theorem triangleEntryInv_reversed :
    let D := Cob3l.homMk (Cobordism.disks
      ((triangle' (Equiv.swap 0 2)).smoothing ![false, true, true])
      ((triangle (Equiv.swap 0 2)).smoothing ![false, true, true]))
    triangleEntryInv (Equiv.swap 0 2) ![false, true, true] ![false, true, true] = (-1 : ℤ) • D ∧
      D ≠ 0 := by
  intro D
  refine ⟨?_, fun e => one_ne_zero
    (eq_zero_of_zsmul_homMk_disks_triangle_reversed ((one_smul ℤ _).trans e))⟩
  have ho : (triangle (Equiv.swap 0 2)).oddOver = ![false, false, false] := by
    change (![decide (Equiv.swap (0 : Fin 3) 2 0 < Equiv.swap (0 : Fin 3) 2 1),
      decide (Equiv.swap (0 : Fin 3) 2 0 < Equiv.swap (0 : Fin 3) 2 2),
      decide (Equiv.swap (0 : Fin 3) 2 1 < Equiv.swap (0 : Fin 3) 2 2)] : Fin 3 → Bool) = _
    decide +kernel
  have hne : (![false, true, true] : Fin 3 → Bool) ≠ triangleEdge ![false, false, false] false ∧
      (![false, true, true] : Fin 3 → Bool) ≠ triangleCircle ![false, false, false] ∧
      (![false, true, true] : Fin 3 → Bool) ≠ triangleEdge ![false, false, false] true ∧
      (![false, true, true] : Fin 3 → Bool) =
        triangleIdent ![false, false, false] ![false, true, true] := by
    decide
  unfold triangleEntryInv
  refine (reducedHom_apply_of_row_col
    (X := fun s => Cob3l.of ((triangle' (Equiv.swap 0 2)).smoothing s))
    (Y := fun s => Cob3l.of ((triangle (Equiv.swap 0 2)).smoothing s)) _ _ _ _ _
    (fun u => if_neg fun k => ?_) fun u => if_neg fun k => ?_).trans ?_
  · rw [ho] at k
    rcases k with ⟨e, -⟩ | ⟨e, -⟩
    · exact hne.2.1 e
    · exact hne.2.2.1 e
  · rw [ho] at k
    rcases k with ⟨-, e⟩ | ⟨-, e⟩
    · exact hne.1 e
    · exact hne.2.1 e
  · refine (circleIdentInv_apply _ _ ?_ ?_).trans (congrArg (· • _) ?_)
    · rw [ho]; exact not_or.2 ⟨hne.1, not_or.2 ⟨hne.2.1, hne.2.2.1⟩⟩
    · rw [ho]; exact hne.2.2.2
    · rw [ho]; decide

end BarNatan.ReidemeisterEntrySanity
