/-
Automorphisms of degree zero of the brackets of tangle diagrams.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.CrossinglessBracket
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.MovieLocalSign
import Canon.Lemmas.BarNatan.MovieNoJunk

/-!
# Automorphisms of degree zero of the bracket of a tangle diagram

The Khovanov bracket of an oriented tangle diagram without crossings is one smoothing in degree
`0`, so a homotopy equivalence of degree `0` from the bracket to itself is an automorphism of
degree `0` of that smoothing in `Cob3l`, and two of them are homotopic only if they are equal.
For a diagram with crossings, such a homotopy equivalence is a chain endomorphism of the formal
complex of the cube of smoothings.

## Main definitions and results

* `BarNatan.crossinglessEntry`: the entries, between the smoothings of a diagram without
  crossings, that are a given endomorphism of its smoothing.
* `BarNatan.LocalEquiv.ofCrossingless`: an automorphism of degree `0` of the smoothing as a
  homotopy equivalence of degree `0` of the bracket.
* `BarNatan.LocalEquiv.unitOfCrossingless`: the identity and minus the identity.
* `BarNatan.eq_of_map_bracketHom_crossinglessEntry_eq`: nothing is lost modulo homotopy.
* `BarNatan.LocalEquiv.exists_map_bracketHom_eq_zsmul_id`: when the smoothing has no loops and
  its disk can be closed up, every homotopy equivalence of degree `0` of the bracket is the
  identity or minus the identity.
* `BarNatan.zsmul_id_injective_of_crossingless`: the integer multiples of the identity of the
  bracket are pairwise different modulo homotopy, when the disk can be closed up.
* `BarNatan.LocalEquiv.map_bracketHom_eq_id_or_eq_neg_id_of_rigid`: with crossings, the same
  conclusion when every chain endomorphism of degree `0` of the formal complex of the cube is
  homotopic to a multiple of the identity, of which only the identity and its negative are
  invertible.
* `BarNatan.map_bracketHom_eq_zsmul_id_of_order`: whether the chain map with given entries is a
  given multiple of the identity, up to homotopy, does not depend on the order in which the
  states of the diagram are listed.
-/

open CategoryTheory

namespace BarNatan

section Crossingless

variable {s : List Bool} {P : OrientedTangleDiagram s}

/-- The chain map between the bracket of a diagram without crossings and itself is never the
zero default of `bracketHom`: all entries commute with the differentials, which are zero. -/
theorem bracketHom_eq_crossinglessHom (hP : P.numCrossings = 0) (so so' : LinearOrder P.State)
    (m : ∀ a a' : P.State, Cob3l.of (P.smoothing a) ⟶ Cob3l.of (P.smoothing a')) :
    bracketHom P P so so' m = crossinglessHom hP hP so so' m := by
  unfold bracketHom
  rw [dif_pos ⟨isCommCube_of_crossingless hP, isCommCube_of_crossingless hP,
    cubeEdge_comm_of_crossingless hP hP m⟩]
  rfl

/-- The entries between the smoothings of a diagram without crossings that are the
endomorphism `f` of its smoothing: the diagram has one state, named in many ways. -/
noncomputable def crossinglessEntry (hP : P.numCrossings = 0)
    (f : Cob3l.of (P.smoothing (crossinglessState hP)) ⟶
      Cob3l.of (P.smoothing (crossinglessState hP))) (a a' : P.State) :
    Cob3l.of (P.smoothing a) ⟶ Cob3l.of (P.smoothing a') :=
  eqToHom (by rw [state_eq_of_crossingless hP a (crossinglessState hP)]) ≫ f ≫
    eqToHom (by rw [state_eq_of_crossingless hP a' (crossinglessState hP)])

/-- At the state of a diagram without crossings, the entry of `crossinglessEntry` is the given
endomorphism itself. -/
theorem crossinglessEntry_self (hP : P.numCrossings = 0)
    (f : Cob3l.of (P.smoothing (crossinglessState hP)) ⟶
      Cob3l.of (P.smoothing (crossinglessState hP))) :
    crossinglessEntry hP f (crossinglessState hP) (crossinglessState hP) = f := by
  simp [crossinglessEntry]

/-- All entries between the smoothings of a diagram without crossings are the endomorphism of
its smoothing that they give at its state. -/
theorem eq_crossinglessEntry (hP : P.numCrossings = 0)
    (m : ∀ a a' : P.State, Cob3l.of (P.smoothing a) ⟶ Cob3l.of (P.smoothing a')) :
    m = crossinglessEntry hP (m (crossinglessState hP) (crossinglessState hP)) := by
  funext a a'
  obtain rfl := state_eq_of_crossingless hP (crossinglessState hP) a
  obtain rfl := state_eq_of_crossingless hP (crossinglessState hP) a'
  rw [crossinglessEntry_self]

/-- The entries that are `n` times the identity of the smoothing are `n` times the entries of
the identity matrix. -/
theorem crossinglessEntry_zsmul_id (hP : P.numCrossings = 0) (n : ℤ) :
    crossinglessEntry hP (n • 𝟙 _) =
      fun a c => n • cubeDelta (fun u => Cob3l.of (P.smoothing u)) a c := by
  refine ((eq_crossinglessEntry hP _).trans ?_).symm
  rw [cubeDelta_self]

/-- The degree shift of the smoothing of a diagram without crossings is zero. -/
theorem LocalEquiv.grade_of_crossingless (hP : P.numCrossings = 0) (a : P.State) :
    LocalEquiv.grade P a = 0 :=
  have := TangleDiagram.isEmpty_crossing _ hP
  LocalEquiv.grade_of_isEmpty P a

/-- **An automorphism of degree `0` of the smoothing of a diagram without crossings is a
homotopy equivalence of degree `0` from its bracket to itself**: `f` is a morphism of degree `0`
of `Cob3l` from the smoothing to itself, with the inverse `g`. -/
noncomputable def LocalEquiv.ofCrossingless (hP : P.numCrossings = 0)
    (f g : Cob3l.of (P.smoothing (crossinglessState hP)) ⟶
      Cob3l.of (P.smoothing (crossinglessState hP)))
    (hf : f ∈ Cob3l.homogeneous (P.smoothing (crossinglessState hP))
      (P.smoothing (crossinglessState hP)) 0)
    (hfg : f ≫ g = 𝟙 _) (hgf : g ≫ f = 𝟙 _) : LocalEquiv P P where
  entry := crossinglessEntry hP f
  comm := cubeEdge_comm_of_crossingless hP hP _
  degree a a' := by
    obtain rfl := state_eq_of_crossingless hP (crossinglessState hP) a
    obtain rfl := state_eq_of_crossingless hP (crossinglessState hP) a'
    rw [crossinglessEntry_self, sub_self]
    exact hf
  support a a' h := absurd (by rw [state_eq_of_crossingless hP a a']) h
  isEquiv so so' := by
    refine (isIso_quotient_map_bracketMap_iff so so' _).2 ?_
    rw [bracketHom_eq_crossinglessHom hP]
    have := isIso_crossinglessHom hP hP so so' (crossinglessEntry hP f) (crossinglessEntry hP g)
      (by rw [crossinglessEntry_self, crossinglessEntry_self, hfg])
      (by rw [crossinglessEntry_self, crossinglessEntry_self, hgf])
    infer_instance

/-- Two homotopy equivalences of the bracket of a diagram without crossings given by
endomorphisms of its smoothing are homotopic only if the endomorphisms are equal. -/
theorem eq_of_map_bracketHom_crossinglessEntry_eq (hP : P.numCrossings = 0)
    (so : LinearOrder P.State)
    {f f' : Cob3l.of (P.smoothing (crossinglessState hP)) ⟶
      Cob3l.of (P.smoothing (crossinglessState hP))}
    (h : (KomH.quotient (Mat_ (Cob3l s.length))).map
        (bracketHom P P so so (crossinglessEntry hP f)) =
      (KomH.quotient (Mat_ (Cob3l s.length))).map
        (bracketHom P P so so (crossinglessEntry hP f'))) : f = f' := by
  rw [bracketHom_eq_crossinglessHom hP, bracketHom_eq_crossinglessHom hP] at h
  have h1 := eq_of_quotient_map_crossinglessHom_eq hP hP so so h (crossinglessState hP)
    (crossinglessState hP)
  rwa [crossinglessEntry_self, crossinglessEntry_self] at h1

/-- The class modulo homotopy of the chain map of the bracket of a diagram without crossings
whose entry is `n` times the identity of its smoothing is `n` times the identity. -/
theorem map_bracketHom_crossinglessEntry_zsmul_id (hP : P.numCrossings = 0)
    (so : LinearOrder P.State) (n : ℤ) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map
        (bracketHom P P so so (crossinglessEntry hP (n • 𝟙 _))) = n • 𝟙 _ := by
  rw [bracketHom_eq_crossinglessHom hP, crossinglessEntry_zsmul_id,
    crossinglessHom_zsmul_cubeDelta, KomH.quotient_map_zsmul, CategoryTheory.Functor.map_id]

/-- In `Cob3l`, for a disk that can be closed up by a planar arc diagram, the integer multiples
of the identity of a smoothing are pairwise different. -/
theorem Cob3l.zsmul_id_injective {k : ℕ}
    (hk : ∃ D : ArcDiagram (Fin 1) (fun _ => k) 0, D.IsDrawable) (O : Smoothing k) {n n' : ℤ}
    (h : n • 𝟙 (Cob3l.of O) = n' • 𝟙 (Cob3l.of O)) : n = n' := by
  have h1 : (n - n' + 1) • 𝟙 (Cob3l.of O) = 𝟙 (Cob3l.of O) := by
    rw [add_smul, sub_smul, h, sub_self, zero_add, one_smul]
  have h2 : (n' - n + 1) • 𝟙 (Cob3l.of O) = 𝟙 (Cob3l.of O) := by
    rw [add_smul, sub_smul, h, sub_self, zero_add, one_smul]
  have h3 := Cob3l.eq_one_or_neg_one_of_zsmul_eq_id hk h1
  have h4 := Cob3l.eq_one_or_neg_one_of_zsmul_eq_id hk h2
  omega

/-- For a diagram without crossings whose disk can be closed up by a planar arc diagram, the
integer multiples of the identity of its bracket are pairwise different modulo homotopy. -/
theorem zsmul_id_injective_of_crossingless (hP : P.numCrossings = 0)
    (hk : ∃ D : ArcDiagram (Fin 1) (fun _ => s.length) 0, D.IsDrawable)
    (so : LinearOrder P.State) {n n' : ℤ}
    (h : n • 𝟙 ((KomH.quotient (Mat_ (Cob3l s.length))).obj
        ((toKob s.length).obj (khovanovBracket P inferInstance so))) = n' • 𝟙 _) : n = n' := by
  rw [← map_bracketHom_crossinglessEntry_zsmul_id hP so n,
    ← map_bracketHom_crossinglessEntry_zsmul_id hP so n'] at h
  exact Cob3l.zsmul_id_injective hk _ (eq_of_map_bracketHom_crossinglessEntry_eq hP so h)

/-- The identity, for `u = 1`, or minus the identity, for `u = -1`, of the bracket of a diagram
without crossings, as a homotopy equivalence of degree `0`. -/
noncomputable def LocalEquiv.unitOfCrossingless (hP : P.numCrossings = 0) (u : ℤˣ) :
    LocalEquiv P P :=
  LocalEquiv.ofCrossingless hP ((u : ℤ) • 𝟙 _) ((u : ℤ) • 𝟙 _)
    (zsmul_mem (Cob3l.id_mem_homogeneous _) _)
    (by rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, Int.units_coe_mul_self, one_smul])
    (by rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, Int.units_coe_mul_self, one_smul])

/-- The class modulo homotopy of the identity or minus the identity of the bracket of a diagram
without crossings, as a homotopy equivalence of degree `0`, is that multiple of the identity. -/
theorem LocalEquiv.map_bracketHom_unitOfCrossingless (hP : P.numCrossings = 0) (u : ℤˣ)
    (so : LinearOrder P.State) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map
        (bracketHom P P so so (LocalEquiv.unitOfCrossingless hP u).entry) = (u : ℤ) • 𝟙 _ :=
  map_bracketHom_crossinglessEntry_zsmul_id hP so u

/-- **The homotopy equivalences of degree `0` of the bracket of a pairing are the identity and
minus the identity.**  Let `P` be a diagram without crossings whose smoothing has no loops and
whose disk can be closed up by a planar arc diagram.  An endomorphism of degree `0` of the
smoothing is an integer multiple of the identity, and the integer is `1` or `-1` when the
endomorphism is invertible. -/
theorem LocalEquiv.exists_map_bracketHom_eq_zsmul_id (hP : P.numCrossings = 0)
    [IsEmpty (P.smoothing (crossinglessState hP)).Loop]
    (hk : ∃ D : ArcDiagram (Fin 1) (fun _ => s.length) 0, D.IsDrawable)
    (φ : LocalEquiv P P) (so : LinearOrder P.State) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P P so so φ.entry) =
        n • 𝟙 _ := by
  have := TangleDiagram.isEmpty_crossing _ hP
  have hd := φ.degree (crossinglessState hP) (crossinglessState hP)
  rw [sub_self] at hd
  obtain ⟨n, hn⟩ := Cob3l.exists_eq_zsmul_id_of_mem_homogeneous hd
  refine ⟨n, ?_, ?_⟩
  · obtain ⟨g, ⟨Hg⟩, -⟩ := exists_homotopy_of_isIso_quotient_map_bracketHom P P so so
      φ.entry (isCommCube_of_crossingless hP) (isCommCube_of_crossingless hP) φ.comm
      (φ.isIso_bracketHom so so)
    obtain ⟨b, hb⟩ : ∃ b : Cob3l.of (P.smoothing (crossinglessState hP)) ⟶
        Cob3l.of (P.smoothing (crossinglessState hP)),
        φ.entry (crossinglessState hP) (crossinglessState hP) ≫ b =
          𝟙 (Cob3l.of (P.smoothing (crossinglessState hP))) :=
      exists_comp_eq_id_of_homotopy _ _ _ _ _ _ _ _ _ _ Hg φ.entry rfl
        (crossinglessState hP) (crossinglessState hP)
    rw [hn, Preadditive.zsmul_comp, Category.id_comp] at hb
    exact Cob3l.eq_one_or_neg_one_of_zsmul_eq_id hk hb
  · rw [eq_crossinglessEntry hP φ.entry, hn, map_bracketHom_crossinglessEntry_zsmul_id]

end Crossingless

section Rigid

variable {s : List Bool} {L : OrientedTangleDiagram s}

/-- The entries of the identity matrix commute with the differentials of a bracket. -/
theorem isChainMap_cubeDelta_self (L : OrientedTangleDiagram s) :
    IsChainMap L L (cubeDelta fun a => Cob3l.of (L.smoothing a)) := by
  intro j a _ a' _
  rw [sum_cubeDelta_comp _ (Finset.mem_univ a)
      (fun b' => cubeEdge L.cubeEdgeMap inferInstance b' a'),
    sum_comp_cubeDelta _ (Finset.mem_univ a')
      (fun b => cubeEdge L.cubeEdgeMap inferInstance a b)]

/-- The chain map between the bracket of a diagram whose cube of cobordisms commutes and itself
that has the entries of the identity matrix is the identity. -/
theorem bracketHom_cubeDelta_eq_id (hK : IsCommCube L.cubeFreeMap) (so : LinearOrder L.State) :
    bracketHom L L so so (cubeDelta fun u => Cob3l.of (L.smoothing u)) = 𝟙 _ := by
  unfold bracketHom
  rw [dif_pos ⟨hK, hK, isChainMap_cubeDelta_self L⟩, ← one_smul ℤ (𝟙 _)]
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_)
    (eqToHom_conj_zsmul_id _ _ 1)
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_)
    (eqToHom_conj_zsmul_id _ _ 1)
  ext j : 1
  change cubeMatrix (cubeDelta fun u => Cob3l.of (L.smoothing u))
    so L.numNegative j so L.numNegative j = (1 : ℤ) • 𝟙 _
  rw [cubeMatrix_cubeDelta]
  exact (one_smul ℤ _).symm

/-- **A homotopy equivalence of degree `0` of the bracket of a diagram with a rigid cube is the
identity or minus the identity, up to homotopy.**  Suppose that every chain endomorphism of the
formal complex of the cube of `L` whose entries are homogeneous of degree the difference of
the heights of the states is homotopic to an integer multiple of the identity, and that only
the multiples `1` and `-1` of a chain endomorphism are homotopic to the identity.  Then the
class modulo homotopy of a homotopy equivalence of degree `0` from the bracket of `L` to itself
is the identity or its negative. -/
theorem LocalEquiv.map_bracketHom_eq_id_or_eq_neg_id_of_rigid (hK : IsCommCube L.cubeFreeMap)
    (so : LinearOrder L.State)
    (hrig : ∀ (Φ : cubeComplex L.cubeEdgeMap (hK.map_functor (Cob3l.quotient s.length))
          inferInstance so L.numNegative ⟶
          cubeComplex L.cubeEdgeMap (hK.map_functor (Cob3l.quotient s.length))
            inferInstance so L.numNegative)
        (m : ∀ a a' : L.State, Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L.smoothing a')),
        (∀ j, Φ.f j = cubeMatrix m so L.numNegative j so L.numNegative j) →
        (∀ a a', m a a' ∈ Cob3l.homogeneous (L.smoothing a) (L.smoothing a')
          ((cubeHeight a : ℤ) - cubeHeight a')) →
        ∃ n : ℤ, Nonempty (Homotopy Φ (n • 𝟙 _)))
    (hunit : ∀ (n : ℤ) (β : cubeComplex L.cubeEdgeMap
          (hK.map_functor (Cob3l.quotient s.length)) inferInstance so L.numNegative ⟶
          cubeComplex L.cubeEdgeMap (hK.map_functor (Cob3l.quotient s.length))
            inferInstance so L.numNegative),
        Homotopy (n • β) (𝟙 _) → n = 1 ∨ n = -1)
    (φ : LocalEquiv L L) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L so so φ.entry) = 𝟙 _ ∨
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L so so φ.entry) = -𝟙 _ := by
  have hd : ∀ a a', φ.entry a a' ∈ Cob3l.homogeneous (L.smoothing a) (L.smoothing a')
      ((cubeHeight a : ℤ) - cubeHeight a') := fun a a' => by
    have h := φ.degree a a'
    have e : LocalEquiv.grade L a - LocalEquiv.grade L a' =
        (cubeHeight a : ℤ) - cubeHeight a' := by
      unfold LocalEquiv.grade
      ring
    rwa [e] at h
  obtain ⟨n, ⟨H⟩⟩ := hrig (cubeComplexHom (hK.map_functor (Cob3l.quotient s.length))
    (hK.map_functor (Cob3l.quotient s.length)) inferInstance so L.numNegative inferInstance so
    L.numNegative φ.entry φ.comm) φ.entry (fun j => rfl) hd
  have hid : cubeComplexHom (hK.map_functor (Cob3l.quotient s.length))
      (hK.map_functor (Cob3l.quotient s.length)) inferInstance so L.numNegative inferInstance so
      L.numNegative (cubeDelta fun u => Cob3l.of (L.smoothing u)) (isChainMap_cubeDelta_self L) =
      𝟙 (cubeComplex L.cubeEdgeMap (hK.map_functor (Cob3l.quotient s.length)) inferInstance so
        L.numNegative) := by
    ext j : 1
    exact cubeMatrix_cubeDelta (fun u => Cob3l.of (L.smoothing u)) so L.numNegative j
  have h1 := quotient_map_bracketHom_eq_zsmul L L so so φ.entry
    (cubeDelta fun u => Cob3l.of (L.smoothing u)) hK hK φ.comm (isChainMap_cubeDelta_self L) n
    (H.trans (Homotopy.ofEq (by rw [hid]; rfl)))
  rw [bracketHom_cubeDelta_eq_id hK, CategoryTheory.Functor.map_id] at h1
  obtain ⟨g, ⟨Hg⟩, -⟩ := exists_homotopy_of_isIso_quotient_map_bracketHom L L so so φ.entry
    hK hK φ.comm (φ.isIso_bracketHom so so)
  have e : (n • 𝟙 _) ≫ g = n • g :=
    (Preadditive.zsmul_comp (𝟙 _) g n).trans (congrArg (n • ·) (Category.id_comp g))
  have hn := hunit n g ((Homotopy.ofEq e.symm).trans ((H.symm.compRight g).trans Hg))
  rcases hn with rfl | rfl
  · exact Or.inl (h1.trans (one_smul ℤ _))
  · exact Or.inr (h1.trans (neg_one_zsmul _))

end Rigid

section Reorder

variable {s : List Bool} {L : OrientedTangleDiagram s}

/-- The chain map with the entries of the identity matrix between the brackets of a diagram
with its states listed in two orders, followed by the chain map with the entries `m`, is the
chain map with the entries `m`. -/
theorem bracketHom_cubeDelta_comp (hK : IsCommCube L.cubeFreeMap)
    (so so' so'' : LinearOrder L.State)
    (m : ∀ a a' : L.State, Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L.smoothing a'))
    (hm : IsChainMap L L m) :
    bracketHom L L so so' (cubeDelta fun u => Cob3l.of (L.smoothing u)) ≫
        bracketHom L L so' so'' m = bracketHom L L so so'' m := by
  unfold bracketHom
  rw [dif_pos ⟨hK, hK, isChainMap_cubeDelta_self L⟩, dif_pos ⟨hK, hK, hm⟩,
    dif_pos ⟨hK, hK, hm⟩]
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  refine ObjectProperty.hom_ext _ ?_
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  ext j : 1
  exact cubeMatrix_cubeDelta_comp m so L.numNegative j so' L.numNegative j so'' L.numNegative j
    fun _ h => h

/-- The chain map with the entries `m`, followed by the chain map with the entries of the
identity matrix between the brackets of a diagram with its states listed in two orders, is the
chain map with the entries `m`. -/
theorem bracketHom_comp_cubeDelta (hK : IsCommCube L.cubeFreeMap)
    (so so' so'' : LinearOrder L.State)
    (m : ∀ a a' : L.State, Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L.smoothing a'))
    (hm : IsChainMap L L m) :
    bracketHom L L so so' m ≫
        bracketHom L L so' so'' (cubeDelta fun u => Cob3l.of (L.smoothing u)) =
      bracketHom L L so so'' m := by
  unfold bracketHom
  rw [dif_pos ⟨hK, hK, hm⟩, dif_pos ⟨hK, hK, isChainMap_cubeDelta_self L⟩,
    dif_pos ⟨hK, hK, hm⟩]
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  refine ObjectProperty.hom_ext _ ?_
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  ext j : 1
  exact cubeMatrix_comp_cubeDelta m so L.numNegative j so' L.numNegative j so'' L.numNegative j
    fun _ h => h

/-- **The order of the states does not matter.**  If the class modulo homotopy of the chain map
with the entries `m` between the bracket of a diagram and itself is `n` times the identity
when the states are listed in the order `so`, it is so when they are listed in any other
order: the two brackets are isomorphic by the chain map with the entries of the identity
matrix, and the chain maps with the entries `m` correspond. -/
theorem map_bracketHom_eq_zsmul_id_of_order (hK : IsCommCube L.cubeFreeMap)
    (so so' : LinearOrder L.State)
    (m : ∀ a a' : L.State, Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L.smoothing a'))
    (hm : IsChainMap L L m) (n : ℤ)
    (h : (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L so so m) = n • 𝟙 _) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L so' so' m) = n • 𝟙 _ := by
  have e : bracketHom L L so' so' m =
      bracketHom L L so' so (cubeDelta fun u => Cob3l.of (L.smoothing u)) ≫
        bracketHom L L so so m ≫
          bracketHom L L so so' (cubeDelta fun u => Cob3l.of (L.smoothing u)) := by
    rw [bracketHom_comp_cubeDelta hK so so so' m hm, bracketHom_cubeDelta_comp hK so' so so' m hm]
  rw [e, Functor.map_comp, Functor.map_comp, h, Preadditive.zsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul, ← Functor.map_comp,
    bracketHom_cubeDelta_comp hK so' so so' _ (isChainMap_cubeDelta_self L),
    bracketHom_cubeDelta_eq_id hK, CategoryTheory.Functor.map_id]

end Reorder

end BarNatan
