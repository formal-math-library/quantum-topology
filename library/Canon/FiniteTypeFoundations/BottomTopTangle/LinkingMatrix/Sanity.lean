/-
Tests for the linking matrices of bottom-top tangles and of cobordisms.
-/
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.FiniteTypeFoundations.BottomTopTangle.LinkingMatrix
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents.Sanity
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Linking
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport
import Canon.Lemmas.FiniteTypeFoundations.Topology.DoubleHandlebody

/-!
# Tests for linking matrices

The unknotted bottom component with framing `n` has the linking matrix `n`; in a homology cube the
matrix exists and is unique, and it depends only on the presented cobordism.
-/

noncomputable section

namespace FiniteTypeFoundations.LinkingMatrixSanity

open Set Topology AlgebraicTopology

variable {g f : ℕ}

theorem isHomologyCube_cube : cubeCobordism.IsHomologyCube :=
  have : ContractibleSpace cubeCobordism.carrier :=
    convex_standardCube.contractibleSpace ⟨0, by simp [standardCube]⟩
  hasHomologyOfPoint_of_contractibleSpace ℤ cubeCobordism.carrier

/-- **Example.**  The unknotted bottom component with framing `n` lies in a homology cube and has
the linking matrix `n`. -/
theorem twistedBottomTangle_isLinkingMatrix (n : ℤ) :
    (twistedBottomTangle n).toCobordism.IsHomologyCube ∧
      (twistedBottomTangle n).IsLinkingMatrix fun _ _ => n :=
  ⟨isHomologyCube_cube, (twistedBottomTangle_isLinkingMatrix_iff n _).2 rfl⟩

/-- **Value.**  The linking matrix of that component is its framing number and nothing else. -/
theorem twistedBottomTangle_linking_eq (n m : ℤ) :
    (twistedBottomTangle n).IsLinkingMatrix (fun _ _ => m) ↔ m = n :=
  twistedBottomTangle_isLinkingMatrix_iff n _

/-- **Counterexample.**  The framings `1` and `-1` are told apart. -/
theorem not_isLinkingMatrix_neg_one :
    ¬ (twistedBottomTangle 1).IsLinkingMatrix fun _ _ => -1 := by
  rw [twistedBottomTangle_linking_eq]
  norm_num

/-- **Example.**  The empty tangle has the empty matrix. -/
theorem emptyTangle_isLinkingMatrix : emptyTangle.IsLinkingMatrix 0 := fun b => isEmptyElim b

/-- **Property.**  In a homology cube every bottom-top tangle has exactly one linking matrix. -/
theorem existsUnique_linkingMatrix (T : BottomTopTangle g f) (h : T.toCobordism.IsHomologyCube) :
    ∃! L, T.IsLinkingMatrix L :=
  T.existsUnique_isLinkingMatrix h

/-- **Property.**  In a homology cube the meridians are a basis of the first homology of the
exterior, so that the coordinates of the longitudes are well defined. -/
theorem meridians_basis (T : BottomTopTangle g f) (h : T.toCobordism.IsHomologyCube) :
    (∀ n : ArcIndex g f → ℤ,
      ∑ a, n a • T.exteriorClass (T.meridian a) = 0 → ∀ a, n a = 0) ∧
    ∀ x, ∃ n : ArcIndex g f → ℤ, x = ∑ a, n a • T.exteriorClass (T.meridian a) :=
  ⟨fun n hn a => T.meridians_independent
      (BottomTopTangle.subsingleton_of_isHomologyCube h two_ne_zero) n hn a,
    T.exists_sum_meridians (BottomTopTangle.subsingleton_of_isHomologyCube h one_ne_zero)⟩

/-- **Example.**  For every integer `n` some cobordism from the square to `F_1` has the linking
matrix `n`: the exterior of the unknotted component with framing `n`. -/
theorem exists_cobordism_isLinkingMatrix (n : ℤ) :
    ∃ M : Cobordism 0 1, M.IsLinkingMatrix fun _ _ => n := by
  obtain ⟨M, hM⟩ := (twistedBottomTangle n).exists_presents
  exact ⟨M, twistedBottomTangle n, (twistedBottomTangle_isLinkingMatrix n).1, hM,
    (twistedBottomTangle_isLinkingMatrix n).2⟩

/-- **Value.**  A cobordism presented by the unknotted component with framing `n` has that
linking matrix only. -/
theorem cobordism_linking_eq (n : ℤ) (M : Cobordism 0 1)
    (hM : (twistedBottomTangle n).Presents M) (m : ℤ) :
    M.IsLinkingMatrix (fun _ _ => m) ↔ m = n := by
  have hn : M.IsLinkingMatrix fun _ _ => n :=
    ⟨twistedBottomTangle n, (twistedBottomTangle_isLinkingMatrix n).1, hM,
      (twistedBottomTangle_isLinkingMatrix n).2⟩
  exact ⟨fun hm => congrFun (congrFun (hm.unique hn) theArc) theArc, fun h => h ▸ hn⟩

/-- **Property.**  A cobordism has at most one linking matrix: it does not depend on the tangle
presenting it. -/
theorem isLinkingMatrix_unique (M : Cobordism g f)
    {L L' : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (h : M.IsLinkingMatrix L)
    (h' : M.IsLinkingMatrix L') : L = L' :=
  h.unique h'

/-- **Property.**  A cobordism presented in a homology cube has a linking matrix, that of the
tangle. -/
theorem exists_isLinkingMatrix {M : Cobordism g f} {T : BottomTopTangle g f}
    (hT : T.toCobordism.IsHomologyCube) (hM : T.Presents M) :
    ∃! L, M.IsLinkingMatrix L := by
  obtain ⟨L, hL, -⟩ := T.existsUnique_isLinkingMatrix hT
  exact ⟨L, ⟨T, hT, hM, hL⟩, fun L' hL' => hL'.unique ⟨T, hT, hM, hL⟩⟩

/-- **Property.**  For the Lagrangian cobordisms of the source the notion is the source's: such a
cobordism has exactly one linking matrix, and it is zero between top components. -/
theorem existsUnique_of_isLagrangian {g f : ℕ} {M : Cobordism g f} (hM : M.IsLagrangian) :
    (∃! L, M.IsLinkingMatrix L) ∧
      ∀ L, M.IsLinkingMatrix L → ∀ i j : Fin g, L (.inl i) (.inl j) = 0 := by
  obtain ⟨T, hT, hTM⟩ := hM.exists_presents_isHomologyCube
  exact ⟨exists_isLinkingMatrix hT hTM,
    fun L hL => hM.linkingMatrix_inl_inl hL⟩

/-- **Property.**  In the cobordism itself the linking matrix expands the loops of the two
surfaces standing for longitudes in those standing for meridians. -/
theorem isLinkingMatrix_classes {M : Cobordism g f}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (h : M.IsLinkingMatrix L) (b : ArcIndex g f) :
    M.longitudeClass b = ∑ a, L a b • M.meridianClass a := by
  obtain ⟨T, -, hM, hL⟩ := h
  exact hL.classes hM b

/-- **Value.**  The linking matrix of the identity of `F_g` has `+1` between the top and the
bottom component of the same number, in both orders, and `0` elsewhere, the diagonal included. -/
theorem identity_isLinkingMatrix_iff (g : ℕ) (L : Matrix (ArcIndex g g) (ArcIndex g g) ℤ) :
    (Cobordism.identity g).IsLinkingMatrix L ↔ L = fun a b => if a = Sum.swap b then 1 else 0 := by
  obtain ⟨T, hT, hM, hL⟩ := BottomTopTanglePresentsSanity.exists_presents_identity g
  exact ⟨fun h => h.unique ⟨T, hT, hM, hL⟩, fun h => h ▸ ⟨T, hT, hM, hL⟩⟩

/-- **Property.**  A cobordism of squares with a linking matrix is a homology cube. -/
theorem isHomologyCube_of_isLinkingMatrix {M : Cobordism 0 0}
    {L : Matrix (ArcIndex 0 0) (ArcIndex 0 0) ℤ} (h : M.IsLinkingMatrix L) :
    M.IsHomologyCube := by
  obtain ⟨T, hT, ⟨j, hj, hr, -⟩, -⟩ := h
  have hu : range j = univ := by
    rw [hr]
    simp [BottomTopTangle.exterior]
  exact (hasHomologyOfPoint_congr ℤ (hj.toHomeomorph.trans ((Homeomorph.setCongr hu).trans
    (Homeomorph.Set.univ _)))).2 hT

/-- **Counterexample.**  Some cobordism of squares has no linking matrix. -/
theorem exists_not_isLinkingMatrix :
    ∃ M : Cobordism 0 0, ∀ L, ¬ M.IsLinkingMatrix L := by
  obtain ⟨M, hM⟩ := exists_not_isHomologyCube
  exact ⟨M, fun L h => hM (isHomologyCube_of_isLinkingMatrix h)⟩

end FiniteTypeFoundations.LinkingMatrixSanity

end
