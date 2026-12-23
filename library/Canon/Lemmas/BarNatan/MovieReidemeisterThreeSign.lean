/-
The chain maps of the third Reidemeister move are unique up to sign and up to homotopy.
-/
import Canon.Lemmas.BarNatan.MovieLocalSign
import Canon.Lemmas.BarNatan.MovieReidemeisterThree
import Canon.Lemmas.BarNatan.TriangleRigid
import Canon.Lemmas.BarNatan.TriangleUnit

/-!
# The third Reidemeister move, up to sign

Two chain maps of degree `0` between the brackets of the two sides of the third Reidemeister
move that are homotopy equivalences agree up to sign and up to homotopy
(`BarNatan.map_bracketHom_eq_or_eq_neg_of_triangle` and
`BarNatan.map_bracketHom_eq_or_eq_neg_of_triangle'`; Bar-Natan, *Khovanov's homology for
tangles and cobordisms*, Section 8.3).  A chain endomorphism of degree `0` of the formal complex
of the cube of the first triangle lifts to the category of smoothings with degree shifts,
where it is homotopic to an integer multiple of the identity
(`Canon/Lemmas/BarNatan/TriangleRigid.lean`); so a chain map of degree `0` between the two
brackets is homotopic to an integer multiple `n` of the homotopy equivalence of the invariance
proof, and `n` is `1` or `-1` when the chain map is invertible up to homotopy
(`Canon/Lemmas/BarNatan/TriangleUnit.lean`).  In particular the bracket of the triangle is not
contractible: a chain map out of it or into it that is invertible up to homotopy has a nonzero
entry (`BarNatan.exists_entry_ne_zero_of_triangle` and
`BarNatan.exists_entry_ne_zero_of_triangle'`).
-/

open CategoryTheory

namespace BarNatan

section Algebra

universe v u

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V] {c : ComplexShape ι}
  {A B : HomologicalComplex V c}

/-- A chain map `f` such that `f` followed by a homotopy inverse of `p` is homotopic to `n`
times the identity is homotopic to `n • p`. -/
theorem nonempty_homotopy_zsmul_of_comp_homotopy (f p : A ⟶ B) (q : B ⟶ A) (n : ℤ)
    (Hqp : Homotopy (q ≫ p) (𝟙 B)) (H : Homotopy (f ≫ q) (n • 𝟙 A)) :
    Nonempty (Homotopy f (n • p)) :=
  ⟨(Homotopy.ofEq (Category.comp_id f).symm).trans ((Hqp.symm.compLeft f).trans
    ((Homotopy.ofEq (Category.assoc f q p).symm).trans ((H.compRight p).trans
      (Homotopy.ofEq (by rw [Preadditive.zsmul_comp, Category.id_comp])))))⟩

/-- A chain map `f` such that a homotopy inverse of `q` followed by `f` is homotopic to `n`
times the identity is homotopic to `n • q`. -/
theorem nonempty_homotopy_zsmul_of_homotopy_comp (f q : B ⟶ A) (p : A ⟶ B) (n : ℤ)
    (Hqp : Homotopy (q ≫ p) (𝟙 B)) (H : Homotopy (p ≫ f) (n • 𝟙 A)) :
    Nonempty (Homotopy f (n • q)) :=
  ⟨(Homotopy.ofEq (Category.id_comp f).symm).trans ((Hqp.symm.compRight f).trans
    ((Homotopy.ofEq (Category.assoc q p f)).trans ((H.compLeft q).trans
      (Homotopy.ofEq (by rw [Preadditive.comp_zsmul, Category.comp_id])))))⟩

/-- If `f` is homotopic to `n • p` and has a right inverse `g` up to homotopy, then `n` times
`p ≫ g` is homotopic to the identity. -/
theorem nonempty_homotopy_zsmul_comp_id (f p : A ⟶ B) (g : B ⟶ A) (n : ℤ)
    (H : Homotopy f (n • p)) (Hg : Homotopy (f ≫ g) (𝟙 A)) :
    Nonempty (Homotopy (n • (p ≫ g)) (𝟙 A)) :=
  ⟨(Homotopy.ofEq (Preadditive.zsmul_comp _ _ _).symm).trans ((H.symm.compRight g).trans Hg)⟩

/-- If `f` is homotopic to `n • q` and has a left inverse `g` up to homotopy, then `n` times
`g ≫ q` is homotopic to the identity. -/
theorem nonempty_homotopy_zsmul_id_comp (f q : B ⟶ A) (g : A ⟶ B) (n : ℤ)
    (H : Homotopy f (n • q)) (Hg : Homotopy (g ≫ f) (𝟙 A)) :
    Nonempty (Homotopy (n • (g ≫ q)) (𝟙 A)) :=
  ⟨(Homotopy.ofEq (Preadditive.comp_zsmul _ _ _).symm).trans ((H.symm.compLeft g).trans Hg)⟩

end Algebra

/-- If the zero morphism between two objects is an isomorphism, every morphism between them is
zero. -/
theorem eq_zero_of_isIso_zero {V : Type*} [Category V] [Limits.HasZeroMorphisms V] {X Y : V}
    (h : IsIso (0 : X ⟶ Y)) (f : X ⟶ Y) : f = 0 := by
  rw [← Category.id_comp f, ← IsIso.hom_inv_id (0 : X ⟶ Y), Limits.zero_comp, Limits.zero_comp]

/-- The class modulo homotopy of the zero chain map is zero. -/
theorem KomH.quotient_map_zero {C : Type*} [Category C] [Preadditive C] [Limits.HasZeroObject C]
    (K L : Kom C) : (KomH.quotient C).map (0 : K ⟶ L) = 0 := by
  have h := KomH.quotient_map_zsmul (0 : ℤ) (0 : K ⟶ L)
  rwa [zero_smul, zero_smul] at h

section Graded

variable {k : ℕ}

/-- The signed edge maps of the cube with degree shifts of a tangle diagram have the signed
edge maps of the cube of the diagram as underlying morphisms. -/
theorem TangleDiagram.val_cubeEdge_gradedEdge (T : TangleDiagram k) (lo : LinearOrder T.Crossing)
    (s s' : T.State) :
    GCob3l.Hom.val (cubeEdge T.gradedEdge lo s s') = cubeEdge T.cubeEdgeMap lo s s' :=
  (map_cubeEdge T.gradedEdge (GCob3l.forget k) lo s s').trans
    (congrFun (congrFun (cubeEdge_congr (X := fun s => Cob3l.of (T.smoothing s))
      (fun _ _ h => T.val_gradedEdge h) lo) s) s')

/-- **From the cube with degree shifts to chain maps of degree `0`.**  Suppose that every
chain endomorphism of the formal complex of the cube with degree shifts of a tangle diagram is
homotopic to an integer multiple of the identity.  Then so is every chain endomorphism of the
formal complex of the cube of the diagram whose entries are homogeneous of degree the
difference of the heights of the states. -/
theorem TangleDiagram.exists_homotopy_zsmul_id_of_graded (T : TangleDiagram k)
    (hT : IsCommCube T.cubeEdgeMap) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (shift : ℤ)
    (hrig : ∀ φ : cubeComplex T.gradedEdge (T.isCommCube_gradedEdge hT) lo so shift ⟶
        cubeComplex T.gradedEdge (T.isCommCube_gradedEdge hT) lo so shift,
      ∃ n : ℤ, Nonempty (Homotopy φ (n • 𝟙 _)))
    (Φ : cubeComplex T.cubeEdgeMap hT lo so shift ⟶ cubeComplex T.cubeEdgeMap hT lo so shift)
    (c : ∀ s t : T.State, Cob3l.of (T.smoothing s) ⟶ Cob3l.of (T.smoothing t))
    (hΦ : ∀ j, Φ.f j = cubeMatrix c so shift j so shift j)
    (hd : ∀ s t, c s t ∈ Cob3l.homogeneous (T.smoothing s) (T.smoothing t)
      ((cubeHeight s : ℤ) - cubeHeight t)) :
    ∃ n : ℤ, Nonempty (Homotopy Φ (n • 𝟙 _)) := by
  have hc : ∀ j : ℤ, ∀ s ∈ cubeLayer T.Crossing shift j,
      ∀ t ∈ cubeLayer T.Crossing shift (j + 1),
      ∑ t', (GCob3l.homOf (c s t') (hd s t') : T.gradedVertex s ⟶ T.gradedVertex t') ≫
          cubeEdge T.gradedEdge lo t' t =
        ∑ s', cubeEdge T.gradedEdge lo s s' ≫
          (GCob3l.homOf (c s' t) (hd s' t) : T.gradedVertex s' ⟶ T.gradedVertex t) := by
    intro j s hs t ht
    refine GCob3l.hom_ext ?_
    change (GCob3l.forget k).map _ = (GCob3l.forget k).map _
    rw [Functor.map_sum, Functor.map_sum]
    refine (Finset.sum_congr rfl fun t' _ => ?_).trans
      ((comm_of_cubeMatrix_eq Φ c hΦ j hs ht).trans (Finset.sum_congr rfl fun s' _ => ?_))
    · exact congrArg (c s t' ≫ ·) (T.val_cubeEdge_gradedEdge lo t' t)
    · exact congrArg (· ≫ c s' t) (T.val_cubeEdge_gradedEdge lo s s').symm
  obtain ⟨n, ⟨H⟩⟩ := hrig (cubeComplexHom (T.isCommCube_gradedEdge hT)
    (T.isCommCube_gradedEdge hT) lo so shift lo so shift
    (fun s t => (GCob3l.homOf (c s t) (hd s t) : T.gradedVertex s ⟶ T.gradedVertex t)) hc)
  obtain ⟨κ, hκ⟩ := exists_cubeMatrix_eq (X := T.gradedVertex) (Y := T.gradedVertex) so shift so
    shift (fun j => j - 1) fun j => H.hom j (j - 1)
  refine ⟨n, ⟨cubeHomotopy c (fun s t => n • cubeDelta (fun s => Cob3l.of (T.smoothing s)) s t)
    (fun s t => GCob3l.Hom.val (κ s t)) hΦ (fun j => ?_) fun j s hs t ht => ?_⟩⟩
  · exact (congrArg (n • ·) (cubeMatrix_cubeDelta (fun s => Cob3l.of (T.smoothing s)) so shift
      j).symm).trans (cubeMatrix_zsmul n _ so shift j so shift j)
  · have h := entry_eq_of_homotopy H
      (fun s t => (GCob3l.homOf (c s t) (hd s t) : T.gradedVertex s ⟶ T.gradedVertex t))
      (fun s t => n • cubeDelta T.gradedVertex s t) κ j rfl
      ((congrArg (n • ·) (cubeMatrix_cubeDelta T.gradedVertex so shift j).symm).trans
        (cubeMatrix_zsmul n _ so shift j so shift j)) hκ hs ht
    have h' := congrArg (GCob3l.forget k).map h
    rw [Functor.map_add, Functor.map_add, Functor.map_sum, Functor.map_sum, Functor.map_zsmul,
      map_cubeDelta] at h'
    refine h'.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun s' _ => ?_) (Finset.sum_congr rfl fun t' _ => ?_)) rfl)
    · exact congrArg (· ≫ GCob3l.Hom.val (κ s' t)) (T.val_cubeEdge_gradedEdge lo s s')
    · exact congrArg (GCob3l.Hom.val (κ s t') ≫ ·) (T.val_cubeEdge_gradedEdge lo t' t)

end Graded

section Triangle

open TangleDiagram

variable {a b c d e f : Bool}

/-- **The cube of the first triangle: chain endomorphisms of degree `0` and units.**  For the
triangle before the third Reidemeister move, with any directions of its strands, every chain
endomorphism of the formal complex of the cube whose entries are homogeneous of degree the
difference of the heights of the states is homotopic to an integer multiple of the identity,
and only the multiples `1` and `-1` of a chain endomorphism are homotopic to the identity. -/
theorem exists_homotopy_zsmul_id_triangle (p : Equiv.Perm (Fin 3))
    (L : OrientedTangleDiagram [a, b, c, d, e, f]) (hL : L.toTangleDiagram = triangle p)
    (hK : IsCommCube L.cubeEdgeMap) (so : LinearOrder L.State) (shift : ℤ) :
    (∀ (Φ : cubeComplex L.cubeEdgeMap hK inferInstance so shift ⟶
          cubeComplex L.cubeEdgeMap hK inferInstance so shift)
        (m : ∀ s t : L.State, Cob3l.of (L.smoothing s) ⟶ Cob3l.of (L.smoothing t)),
        (∀ j, Φ.f j = cubeMatrix m so shift j so shift j) →
        (∀ s t, m s t ∈ Cob3l.homogeneous (L.smoothing s) (L.smoothing t)
          ((cubeHeight s : ℤ) - cubeHeight t)) →
        ∃ n : ℤ, Nonempty (Homotopy Φ (n • 𝟙 _))) ∧
      ∀ (n : ℤ) (β : cubeComplex L.cubeEdgeMap hK inferInstance so shift ⟶
          cubeComplex L.cubeEdgeMap hK inferInstance so shift),
        Homotopy (n • β) (𝟙 _) → n = 1 ∨ n = -1 := by
  obtain ⟨T, st, h1, h2, h3⟩ := L
  subst hL
  have ho : ¬ (decide (p 0 < p 1) = true ∧ decide (p 0 < p 2) = false ∧
        decide (p 1 < p 2) = true) ∧
      ¬ (decide (p 0 < p 1) = false ∧ decide (p 0 < p 2) = true ∧
        decide (p 1 < p 2) = false) :=
    ⟨by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      exact fun ⟨h₁, h₂, h₃⟩ => h₂ (h₁.trans h₃), by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      exact fun ⟨h₁, h₂, h₃⟩ => h₁ (lt_of_lt_of_le h₂ (not_lt.1 h₃))⟩
  exact ⟨fun Φ m hΦ hd => TangleDiagram.exists_homotopy_zsmul_id_of_graded _ hK inferInstance so
      shift (exists_homotopy_zsmul_id_gradedCubeComplex_triangle _ _ _ ho hK inferInstance so
        shift) Φ m hΦ hd,
    fun n β H => eq_one_or_neg_one_of_homotopy_triangle _ _ _ ho hK inferInstance so shift n β H⟩

/-- **A homotopy equivalence of degree `0` between the brackets of the two triangles is the
equivalence of the invariance proof, up to sign and up to homotopy.**  For the two sides of
the third Reidemeister move there are entries `D` of a homotopy equivalence between the
formal complexes of the two cubes such that every chain map of degree `0` from the bracket of
the first triangle to the bracket of the second that is an isomorphism modulo homotopy is, up
to homotopy, the chain map with the entries `D.hom` or its negative, and every such chain map
in the other direction is the chain map with the entries `D.inv` or its negative. -/
theorem exists_quotient_map_bracketHom_eq_zsmul_of_triangle (p : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram [a, b, c, d, e, f]) (hL : L.toTangleDiagram = triangle p)
    (hL' : L'.toTangleDiagram = triangle' p) :
    ∃ D : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
        L'.numNegative,
      (∀ (m : ∀ (t : L.State) (u : L'.State),
            Cob3l.of (L.smoothing t) ⟶ Cob3l.of (L'.smoothing u))
          (so : LinearOrder L.State) (so' : LinearOrder L'.State), IsChainMap L L' m →
          (∀ t u, m t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
            (LocalEquiv.grade L t - LocalEquiv.grade L' u)) →
          IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
            (bracketHom L L' so so' m)) →
          ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
            (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
                (bracketHom L L' so so' m) =
              n • (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
                (bracketHom L L' so so' D.hom)) ∧
        ∀ (m : ∀ (u : L'.State) (t : L.State),
            Cob3l.of (L'.smoothing u) ⟶ Cob3l.of (L.smoothing t))
          (so : LinearOrder L.State) (so' : LinearOrder L'.State), IsChainMap L' L m →
          (∀ u t, m u t ∈ Cob3l.homogeneous (L'.smoothing u) (L.smoothing t)
            (LocalEquiv.grade L' u - LocalEquiv.grade L t)) →
          IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
            (bracketHom L' L so' so m)) →
          ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
            (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
                (bracketHom L' L so' so m) =
              n • (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
                (bracketHom L' L so' so D.inv) := by
  obtain ⟨D, hD, hD'⟩ := exists_cubeEquivData_triangle p L L' hL hL'
  have hn := OrientedTangleDiagram.numNegative_triangle_eq p L L' hL hL'
  have hp : L.numPositive = L'.numPositive := by
    have h1 := L.numPositive_add_numNegative
    have h2 := L'.numPositive_add_numNegative
    have h3 : L.numCrossings = 3 := (congrArg TangleDiagram.numCrossings hL).trans rfl
    have h4 : L'.numCrossings = 3 := (congrArg TangleDiagram.numCrossings hL').trans rfl
    omega
  have hg : ∀ (x : L.State) (x' : L'.State),
      LocalEquiv.grade L x - LocalEquiv.grade L' x' = (cubeHeight x : ℤ) - cubeHeight x' := by
    intro x x'
    unfold LocalEquiv.grade
    rw [hn, hp]
    ring
  have hg' : ∀ (x' : L'.State) (x : L.State),
      LocalEquiv.grade L' x' - LocalEquiv.grade L x = (cubeHeight x' : ℤ) - cubeHeight x := by
    intro x' x
    unfold LocalEquiv.grade
    rw [hn, hp]
    ring
  have hX := L.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  have hY := L'.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  have hK : IsCommCube L.cubeEdgeMap := hX.map_functor (Cob3l.quotient _)
  have hK' : IsCommCube L'.cubeEdgeMap := hY.map_functor (Cob3l.quotient _)
  have key : ∀ (j : ℤ) (s : L.State), s ∈ cubeLayer L.Crossing (L.numNegative : ℤ) j →
      (cubeHeight s : ℤ) - L.numNegative = j := fun j s hs => by
    rw [(mem_cubeLayer_iff s _ j).1 hs, add_sub_cancel_right]
  have key' : ∀ (j : ℤ) (s : L'.State), s ∈ cubeLayer L'.Crossing (L'.numNegative : ℤ) j →
      (cubeHeight s : ℤ) - L'.numNegative = j := fun j s hs => by
    rw [(mem_cubeLayer_iff s _ j).1 hs, add_sub_cancel_right]
  refine ⟨D, fun m so so' hm hd hi => ?_, fun m so so' hm hd hi => ?_⟩
  · obtain ⟨hR, hU⟩ := exists_homotopy_zsmul_id_triangle p L hL hK so L.numNegative
    obtain ⟨H₂⟩ := D.symm.nonempty_homotopy hK' hK so' so
    obtain ⟨n, ⟨H⟩⟩ := hR
      (cubeComplexHom hK hK' inferInstance so L.numNegative inferInstance so' L'.numNegative m hm ≫
        cubeComplexHom hK' hK inferInstance so' L'.numNegative inferInstance so L.numNegative
          D.inv D.inv_comm)
      (fun s u => ∑ t ∈ cubeLayer L'.Crossing (L'.numNegative : ℤ)
        ((cubeHeight s : ℤ) - L.numNegative), m s t ≫ D.inv t u)
      (fun j => (cubeMatrix_comp m D.inv so _ j so' _ j so _ j).trans
        (cubeMatrix_congr fun s hs u _ => by rw [key j s hs]))
      (fun s u => sum_mem fun t _ => by
        have h := Cob3l.comp_mem_homogeneous (hd s t) (hD' t u)
        rwa [hg, sub_add_sub_cancel] at h)
    obtain ⟨H'⟩ := nonempty_homotopy_zsmul_of_comp_homotopy _ _ _ n H₂ H
    refine ⟨n, ?_, quotient_map_bracketHom_eq_zsmul L L' so so' m D.hom hX hY hm D.hom_comm n H'⟩
    obtain ⟨g, ⟨Hg⟩, -⟩ :=
      exists_homotopy_of_isIso_quotient_map_bracketHom L L' so so' m hX hY hm hi
    obtain ⟨H''⟩ := nonempty_homotopy_zsmul_comp_id _ _ g n H' Hg
    exact hU n _ H''
  · obtain ⟨hR, hU⟩ := exists_homotopy_zsmul_id_triangle p L hL hK so L.numNegative
    obtain ⟨H₂⟩ := D.symm.nonempty_homotopy hK' hK so' so
    obtain ⟨n, ⟨H⟩⟩ := hR
      (cubeComplexHom hK hK' inferInstance so L.numNegative inferInstance so' L'.numNegative
          D.hom D.hom_comm ≫
        cubeComplexHom hK' hK inferInstance so' L'.numNegative inferInstance so L.numNegative m
          hm)
      (fun s u => ∑ t ∈ cubeLayer L'.Crossing (L'.numNegative : ℤ)
        ((cubeHeight s : ℤ) - L.numNegative), D.hom s t ≫ m t u)
      (fun j => (cubeMatrix_comp D.hom m so _ j so' _ j so _ j).trans
        (cubeMatrix_congr fun s hs u _ => by rw [key j s hs]))
      (fun s u => sum_mem fun t _ => by
        have h := Cob3l.comp_mem_homogeneous (hD s t) (hd t u)
        rwa [hg', sub_add_sub_cancel] at h)
    obtain ⟨H'⟩ := nonempty_homotopy_zsmul_of_homotopy_comp _ _ _ n H₂ H
    refine ⟨n, ?_, quotient_map_bracketHom_eq_zsmul L' L so' so m D.inv hY hX hm D.inv_comm n H'⟩
    obtain ⟨g, -, ⟨Hg⟩⟩ :=
      exists_homotopy_of_isIso_quotient_map_bracketHom L' L so' so m hY hX hm hi
    obtain ⟨H''⟩ := nonempty_homotopy_zsmul_id_comp _ _ g n H' Hg
    exact hU n _ H''

/-- Two morphisms of a preadditive category that are the multiples by `1` or `-1` of a third
one agree up to sign. -/
theorem eq_or_eq_neg_of_zsmul {V : Type*} [Category V] [Preadditive V] {X Y : V}
    {x y z : X ⟶ Y} {n n' : ℤ} (hn : n = 1 ∨ n = -1) (hn' : n' = 1 ∨ n' = -1) (hx : x = n • z)
    (hy : y = n' • z) : x = y ∨ x = -y := by
  rw [hx, hy]
  rcases hn with rfl | rfl <;> rcases hn' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by rw [one_smul, neg_smul, one_smul, neg_neg])
  · exact Or.inr (by rw [one_smul, neg_smul, one_smul])
  · exact Or.inl rfl

/-- **The third Reidemeister move, up to sign.**  Two chain maps of degree `0` from the
bracket of three oriented strands around a triangle to the bracket of the three strands after
one of them has been moved across the crossing of the other two that are homotopy
equivalences, given by their entries, agree up to sign and up to homotopy.  The entries are
not assumed to commute with the differentials: entries that do not give the zero map, and if
the zero map between the two brackets is a homotopy equivalence, any two maps between them
agree up to homotopy. -/
theorem map_bracketHom_eq_or_eq_neg_of_triangle (p : Equiv.Perm (Fin 3))
    {L L' : OrientedTangleDiagram [a, b, c, d, e, f]} (hL : L.toTangleDiagram = triangle p)
    (hL' : L'.toTangleDiagram = triangle' p)
    {m₁ m₂ : ∀ (t : L.State) (u : L'.State),
      Cob3l.of (L.smoothing t) ⟶ Cob3l.of (L'.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (d₁ : ∀ t u, m₁ t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u))
    (i₁ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
      (bracketHom L L' so so' m₁)))
    (d₂ : ∀ t u, m₂ t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u))
    (i₂ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
      (bracketHom L L' so so' m₂))) :
    (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map (bracketHom L L' so so' m₁) =
        (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
          (bracketHom L L' so so' m₂) ∨
      (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map (bracketHom L L' so so' m₁) =
        -(KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
          (bracketHom L L' so so' m₂) := by
  by_cases c₁ : IsChainMap L L' m₁
  · by_cases c₂ : IsChainMap L L' m₂
    · obtain ⟨D, hD, -⟩ := exists_quotient_map_bracketHom_eq_zsmul_of_triangle p L L' hL hL'
      obtain ⟨n, hn, h₁⟩ := hD m₁ so so' c₁ d₁ i₁
      obtain ⟨n', hn', h₂⟩ := hD m₂ so so' c₂ d₂ i₂
      exact eq_or_eq_neg_of_zsmul hn hn' h₁ h₂
    · have h0 : bracketHom L L' so so' m₂ = 0 := dif_neg fun h => c₂ h.2.2
      rw [h0, KomH.quotient_map_zero] at i₂ ⊢
      exact Or.inl (eq_zero_of_isIso_zero i₂ _)
  · have h0 : bracketHom L L' so so' m₁ = 0 := dif_neg fun h => c₁ h.2.2
    rw [h0, KomH.quotient_map_zero] at i₁ ⊢
    exact Or.inl (eq_zero_of_isIso_zero i₁ _).symm

/-- **The third Reidemeister move backwards, up to sign.**  Two chain maps of degree `0` from
the bracket of three oriented strands after one of them has been moved across the crossing of
the other two to the bracket of the three strands around a triangle that are homotopy
equivalences, given by their entries, agree up to sign and up to homotopy; the entries are
not assumed to commute with the differentials. -/
theorem map_bracketHom_eq_or_eq_neg_of_triangle' (p : Equiv.Perm (Fin 3))
    {L L' : OrientedTangleDiagram [a, b, c, d, e, f]} (hL : L.toTangleDiagram = triangle p)
    (hL' : L'.toTangleDiagram = triangle' p)
    {m₁ m₂ : ∀ (t : L'.State) (u : L.State),
      Cob3l.of (L'.smoothing t) ⟶ Cob3l.of (L.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (d₁ : ∀ t u, m₁ t u ∈ Cob3l.homogeneous (L'.smoothing t) (L.smoothing u)
      (LocalEquiv.grade L' t - LocalEquiv.grade L u))
    (i₁ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
      (bracketHom L' L so' so m₁)))
    (d₂ : ∀ t u, m₂ t u ∈ Cob3l.homogeneous (L'.smoothing t) (L.smoothing u)
      (LocalEquiv.grade L' t - LocalEquiv.grade L u))
    (i₂ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
      (bracketHom L' L so' so m₂))) :
    (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map (bracketHom L' L so' so m₁) =
        (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
          (bracketHom L' L so' so m₂) ∨
      (KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map (bracketHom L' L so' so m₁) =
        -(KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
          (bracketHom L' L so' so m₂) := by
  by_cases c₁ : IsChainMap L' L m₁
  · by_cases c₂ : IsChainMap L' L m₂
    · obtain ⟨D, -, hD⟩ := exists_quotient_map_bracketHom_eq_zsmul_of_triangle p L L' hL hL'
      obtain ⟨n, hn, h₁⟩ := hD m₁ so so' c₁ d₁ i₁
      obtain ⟨n', hn', h₂⟩ := hD m₂ so so' c₂ d₂ i₂
      exact eq_or_eq_neg_of_zsmul hn hn' h₁ h₂
    · have h0 : bracketHom L' L so' so m₂ = 0 := dif_neg fun h => c₂ h.2.2
      rw [h0, KomH.quotient_map_zero] at i₂ ⊢
      exact Or.inl (eq_zero_of_isIso_zero i₂ _)
  · have h0 : bracketHom L' L so' so m₁ = 0 := dif_neg fun h => c₁ h.2.2
    rw [h0, KomH.quotient_map_zero] at i₁ ⊢
    exact Or.inl (eq_zero_of_isIso_zero i₁ _).symm

/-- **A homotopy equivalence out of the bracket of the first triangle is not zero.**  A chain
map from the bracket of three oriented strands around a triangle to the bracket of a diagram
in the same disk, given by its entries, that is an isomorphism modulo homotopy has a nonzero
entry: the bracket of the triangle is not contractible, and the zero entries commute with the
differentials. -/
theorem exists_entry_ne_zero_of_triangle (p : Equiv.Perm (Fin 3))
    {L L' : OrientedTangleDiagram [a, b, c, d, e, f]} (hL : L.toTangleDiagram = triangle p)
    {m : ∀ (t : L.State) (u : L'.State), Cob3l.of (L.smoothing t) ⟶ Cob3l.of (L'.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (hi : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
      (bracketHom L L' so so' m))) :
    ∃ t u, m t u ≠ 0 := by
  by_contra h0
  have hz : m = fun _ _ => 0 := funext fun t => funext fun u => by
    by_contra h
    exact h0 ⟨t, u, h⟩
  subst hz
  have hm : IsChainMap L L' fun _ _ => 0 := fun j t _ u _ => by
    simp only [Limits.zero_comp, Limits.comp_zero, Finset.sum_const_zero]
  have hX := L.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  have hY := L'.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  obtain ⟨g, ⟨Hg⟩, -⟩ :=
    exists_homotopy_of_isIso_quotient_map_bracketHom L L' so so' _ hX hY hm hi
  have h := (exists_homotopy_zsmul_id_triangle p L hL (hX.map_functor (Cob3l.quotient _)) so
    L.numNegative).2 0 (𝟙 _) ((Homotopy.ofEq (by
      rw [zero_smul]
      exact (Limits.zero_comp (f := g)).symm)).trans Hg)
  omega

/-- **A homotopy equivalence into the bracket of the first triangle is not zero.**  A chain
map from the bracket of a diagram to the bracket of three oriented strands around a triangle
in the same disk, given by its entries, that is an isomorphism modulo homotopy has a nonzero
entry. -/
theorem exists_entry_ne_zero_of_triangle' (p : Equiv.Perm (Fin 3))
    {L L' : OrientedTangleDiagram [a, b, c, d, e, f]} (hL : L.toTangleDiagram = triangle p)
    {m : ∀ (t : L'.State) (u : L.State), Cob3l.of (L'.smoothing t) ⟶ Cob3l.of (L.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (hi : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
      (bracketHom L' L so' so m))) :
    ∃ t u, m t u ≠ 0 := by
  by_contra h0
  have hz : m = fun _ _ => 0 := funext fun t => funext fun u => by
    by_contra h
    exact h0 ⟨t, u, h⟩
  subst hz
  have hm : IsChainMap L' L fun _ _ => 0 := fun j t _ u _ => by
    simp only [Limits.zero_comp, Limits.comp_zero, Finset.sum_const_zero]
  have hX := L.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  have hY := L'.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  obtain ⟨g, -, ⟨Hg⟩⟩ :=
    exists_homotopy_of_isIso_quotient_map_bracketHom L' L so' so _ hY hX hm hi
  have h := (exists_homotopy_zsmul_id_triangle p L hL (hX.map_functor (Cob3l.quotient _)) so
    L.numNegative).2 0 (𝟙 _) ((Homotopy.ofEq (by
      rw [zero_smul]
      exact (Limits.comp_zero (f := g)).symm)).trans Hg)
  omega

end Triangle

end BarNatan
