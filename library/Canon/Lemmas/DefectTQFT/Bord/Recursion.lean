/-
Defect data and decorated manifolds by recursion on the dimension.
-/
import Canon.Lemmas.FurtherTheory.DefectBord.ClosedBordism
import Canon.Lemmas.FurtherTheory.PointDefects.Raise

/-!
# The recursion on the dimension

Defect data and their bordisms can be defined together by recursion on the dimension.  The data
`tail D` are `D` without the labels of points, for the strata of positive dimension.

## Main results

* `DefectTQFT.DefectObj.exists_equiv_closed`: the objects over `D` are the closed manifolds over
  `tail D`.
* `DefectTQFT.DefectData.exists_equiv_recursion`: data of dimension `n + 1` are data of dimension
  `n` with labels of points and decorated spheres around these.
-/

noncomputable section

open CategoryTheory

universe u

namespace DefectTQFT

open StratifiedComplex _root_.FurtherTheory.PointDefects DefectTQFT.FurtherTheory

variable {n : ℕ}

/-- **The objects are closed manifolds.** Let `tail D` be the defect data `D` without the labels of
points.  When all indices are lowered by one, the objects over `D` are exactly the decorated
complexes that are bordisms from the empty manifold to itself over `tail D`. -/
theorem DefectObj.exists_equiv_closed (D : DefectData.{u} (n + 1)) :
    ∃ e : DefectObj D ≃ {P : StratifiedComplex (tail D).Label 0 // ∃ W : DefectBordism
        (DefectObj.empty (tail D)) (DefectObj.empty (tail D)), W.complex = P},
      ∀ M, M.complex = raise (e M).1 := by
  let g (P : {P : StratifiedComplex (tail D).Label 0 // ∃ W : DefectBordism
      (DefectObj.empty (tail D)) (DefectObj.empty (tail D)), W.complex = P}) : DefectObj D :=
    ⟨raise P.1, fun v hv => isModelledAt_tail_iff.1 (by
      obtain ⟨_, W, rfl⟩ := P
      exact (closedPart W).2 v (faces_raise.subset hv))⟩
  have hg : g.Bijective := by
    refine ⟨fun P Q h => Subtype.ext (raise_injective (congrArg DefectObj.complex h)), fun M => ?_⟩
    obtain ⟨K, hK⟩ := M
    obtain ⟨P, rfl⟩ := exists_raise_eq K
    exact ⟨⟨P, closedBordism ⟨P, fun v hv => isModelledAt_tail_iff.2
      (hK v (faces_raise.superset hv))⟩, rfl⟩, rfl⟩
  exact ⟨(Equiv.ofBijective g hg).symm, fun M =>
    congrArg DefectObj.complex ((Equiv.ofBijective g hg).apply_symm_apply M).symm⟩

variable {B : DefectData.{u} n}

/-- The underlying manifold of the bordism `f` from the empty manifold to itself is a sphere. -/
def IsSphereBordism (f : DefectObj.empty B ⟶ DefectObj.empty B) : Prop :=
  ∃ (W : DefectBordism (DefectObj.empty B) (DefectObj.empty B)) (o : ℤˣ), W.toHom = f ∧
    Equivalent W.complex.underlying (joinSphere 0 ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o
      (StratifiedComplex.empty (bulkLabels.{u} n) (n + 1)))

/-- The bordism `g` is `f` with the orientations of all strata reversed. -/
def IsReverseBordism (f g : DefectObj.empty B ⟶ DefectObj.empty B) : Prop :=
  ∃ V W : DefectBordism (DefectObj.empty B) (DefectObj.empty B),
    V.toHom = f ∧ W.toHom = g ∧ W.complex = V.complex.reverse

/-- Labels of points with the decorated spheres around them, over the data `B` for the strata of
positive dimension. -/
abbrev PointSpheres (B : DefectData.{u} n) : Type (u + 1) :=
  Σ P : Type u, {f : P → ℤˣ → (DefectObj.empty B ⟶ DefectObj.empty B) //
    ∀ x, (∀ ε, IsSphereBordism (f x ε)) ∧ IsReverseBordism (f x 1) (f x (-1))}

/-- The decorated spheres around the points with a given label and sign, as bordisms over the data
without labels of points. -/
theorem exists_pointSpheres (D : DefectData.{u} (n + 1)) :
    ∃ f : {f : D.Label 0 → ℤˣ → (DefectObj.empty (tail D) ⟶ DefectObj.empty (tail D)) //
        ∀ x, (∀ ε, IsSphereBordism (f x ε)) ∧ IsReverseBordism (f x 1) (f x (-1))},
      ∀ x ε (W : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D))),
        W.toHom = f.1 x ε ↔ Class.mk (raise W.complex) = D.adjacency 0 x ε := by
  have h (x : D.Label 0) (ε : ℤˣ) : ∃ V : DefectBordism (DefectObj.empty (tail D))
      (DefectObj.empty (tail D)), Class.mk (raise V.complex) = D.adjacency 0 x ε ∧
        IsSphereBordism V.toHom := by
    obtain ⟨S, hS, hm, o, ho⟩ := D.exists_isDefectSphere 0 x ε
    obtain ⟨P, rfl⟩ := exists_raise_eq S
    exact ⟨closedBordism ⟨P, fun v hv => isModelledAt_tail_iff.2 (hm v (faces_raise.superset hv))⟩,
      hS, _, o, rfl, equivalent_underlying_raise_iff.1 ho⟩
  choose V hV hs using h
  have key (x ε) (W : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D))) :
      W.toHom = (V x ε).toHom ↔ Class.mk (raise W.complex) = D.adjacency 0 x ε := by
    rw [toHom_eq_iff_of_empty, ← hV, class_mk_eq_mk_iff]
    exact equivalent_raise.symm
  refine ⟨⟨fun x ε => (V x ε).toHom, fun x => ⟨hs x, V x 1, closedBordism ⟨(V x 1).complex.reverse,
    fun v hv => isModelledAt_tail_iff.2 ?_⟩, rfl, (key x (-1) _).2 ?_, rfl⟩⟩, key⟩
  · exact (congrArg (fun K => IsModelledAt D.adjacency K v) reverse_raise).mp
      ((isModelledAt_tail_iff.1 ((closedPart (V x 1)).2 v hv)).reverse one_pos)
  · exact (congrArg Class.mk reverse_raise.symm).trans
      ((congrArg Class.reverse (hV x 1)).trans (D.adjacency_neg 0 x).symm)

/-- The decorated complexes that are the sphere around a point with the given label and sign. -/
def IsSphereAt (R : Σ B : DefectData.{u} n, PointSpheres B) (x : R.2.1) (ε : ℤˣ)
    (K : StratifiedComplex R.1.Label 0) : Prop :=
  ∃ W : DefectBordism (DefectObj.empty R.1) (DefectObj.empty R.1),
    W.toHom = R.2.2.1 x ε ∧ W.complex = K

theorem pointSpheres_ext {R R' : Σ B : DefectData.{u} n, PointSpheres B}
    (hL : R.1.Label = R'.1.Label) (ha : HEq R.1.adjacency R'.1.adjacency) (hP : R.2.1 = R'.2.1)
    (h : HEq (IsSphereAt R) (IsSphereAt R')) : R = R' := by
  obtain ⟨⟨L, a, _, _⟩, P, f, hf⟩ := R
  obtain ⟨⟨L', a', _, _⟩, P', f', hf'⟩ := R'
  obtain rfl : L = L' := hL
  obtain rfl : a = a' := eq_of_heq ha
  obtain rfl : P = P' := hP
  obtain rfl : f = f' := funext fun x => funext fun ε => by
    obtain ⟨W, hW⟩ := Quotient.exists_rep (f x ε)
    obtain ⟨V, hV, hK⟩ := (congrFun (congrFun (congrFun (eq_of_heq h) x) ε) W.complex).mp
      ⟨W, hW, rfl⟩
    refine hW.symm.trans (Eq.trans ((toHom_eq_iff_of_empty W V).2 ?_) hV)
    exact hK ▸ equivalence_equivalent.refl _
  rfl

/-- Defect data of dimension zero are a set of labels. -/
theorem DefectData.bijective_label_zero :
    Function.Bijective fun D : DefectData.{u} 0 => D.Label 0 := by
  refine ⟨?_, fun S => ⟨⟨fun _ => S, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, rfl⟩⟩
  rintro ⟨L, a, _, _⟩ ⟨L', a', _, _⟩ h
  obtain rfl : L = L' := funext (Fin.cases h fun i => i.elim0)
  obtain rfl : a = a' := funext fun i => i.elim0
  rfl

/-- **The recursion on the dimension.** Defect data of dimension `n + 1` are the same as data of
dimension `n`, for the strata of positive dimension, with a set of labels of points and around each
of these, for each sign, a decorated sphere, as a bordism from the empty manifold to itself; the two
signs give reversed spheres. -/
theorem DefectData.exists_equiv_recursion (n : ℕ) :
    ∃ e : DefectData.{u} (n + 1) ≃ Σ B : DefectData.{u} n, PointSpheres B,
      ∀ D, ∃ f, e D = ⟨tail D, D.Label 0, f⟩ ∧
        ∀ x ε (W : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D))),
          W.toHom = f.1 x ε ↔ Class.mk (raise W.complex) = D.adjacency 0 x ε := by
  choose f hf using exists_pointSpheres.{u} (n := n)
  let F (D : DefectData.{u} (n + 1)) : Σ B : DefectData.{u} n, PointSpheres B :=
    ⟨tail D, D.Label 0, f D⟩
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, fun D => ⟨f D, rfl, hf D⟩⟩
  · rintro ⟨L, a, hn, he⟩ ⟨L', a', hn', he'⟩ h
    obtain rfl : L = L' := funext (Fin.cases (congrArg (fun R => R.2.1) h)
      (congrFun (congrArg (fun R => R.1.Label) h)))
    obtain rfl : a = a' := funext fun i => funext fun x => funext fun ε => by
      induction i using Fin.cases with
      | zero =>
        obtain ⟨W, hW : W.toHom = _⟩ := Quotient.exists_rep ((f ⟨L, a, hn, he⟩).1 x ε)
        have h1 : HEq (IsSphereAt (F ⟨L, a, hn, he⟩)) (IsSphereAt (F ⟨L, a', hn', he'⟩)) := by
          rw [h]
        obtain ⟨V, hV, hK⟩ := (congrFun (congrFun (congrFun (eq_of_heq h1) x) ε) W.complex).mp
          ⟨W, hW, rfl⟩
        exact ((hf _ x ε W).1 hW).symm.trans
          ((congrArg (fun K => Class.mk (raise K)) hK.symm).trans ((hf _ x ε V).1 hV))
      | succ i =>
        have h1 : HEq (F ⟨L, a, hn, he⟩).1.adjacency (F ⟨L, a', hn', he'⟩).1.adjacency := by rw [h]
        exact ((mk_eq_mk_tailSphere_iff ⟨L, a, hn, he⟩).1 rfl).symm.trans
          ((mk_eq_mk_tailSphere_iff ⟨L, a', hn', he'⟩).1
            (congrFun (congrFun (congrFun (eq_of_heq h1) i) x) ε))
    rfl
  · rintro ⟨B, P, g, hg⟩
    choose W o hW ho using fun x ε => (hg x).1 ε
    let L : Fin (n + 2) → Type u := Fin.cases P B.Label
    let r (c : ℕ) : Class (fun i : Fin (n + 1) => L i.succ) c → Class L (c + 1) :=
      Quot.map raise fun _ _ => equivalent_raise.2
    have hr (c : ℕ) : (r c).Injective := by
      rintro ⟨S⟩ ⟨T⟩ h
      exact class_mk_eq_mk_iff.2 (equivalent_raise.1 (class_mk_eq_mk_iff.1 h))
    let a : ∀ i : Fin (n + 1), L i.castSucc → ℤˣ → Class L (i + 1) :=
      Fin.cases (fun x ε => r 0 (.mk (W x ε).complex)) fun i y ε => r _ (B.adjacency i y ε)
    have hW' {x ε} {V : DefectBordism (DefectObj.empty B) (DefectObj.empty B)} :
        V.toHom = g x ε ↔ r 0 (.mk V.complex) = a 0 x ε := by
      rw [← hW, toHom_eq_iff_of_empty]
      exact class_mk_eq_mk_iff.symm.trans (hr 0).eq_iff.symm
    have hn (i x) : a i x (-1) = (a i x 1).reverse := by
      induction i using Fin.cases with
      | zero =>
        obtain ⟨V, V', hV, hV', h⟩ := (hg x).2
        rw [← hW'.1 hV, ← hW'.1 hV', h]
        exact congrArg Class.mk reverse_raise.symm
      | succ i =>
        obtain ⟨S, hS⟩ := (B.adjacency i x 1).exists_rep
        exact (congrArg (r _) ((B.adjacency_neg i x).trans (congrArg Class.reverse hS.symm))).trans
          ((congrArg Class.mk reverse_raise.symm).trans
            (congrArg (fun C => (r _ C).reverse) hS))
    have hm {c v} {K : StratifiedComplex B.Label c} :
        IsModelledAt a (raise (L := L) K) v ↔ IsModelledAt B.adjacency K v :=
      isModelledAt_raise_iff (L := L) (fun _ _ _ _ => (hr _).eq_iff.symm) hn
    let D : DefectData.{u} (n + 1) := ⟨L, a, hn, fun i x ε => by
      induction i using Fin.cases with
      | zero =>
        exact ⟨_, rfl, fun v hv => hm.2 ((closedPart (W x ε)).2 v (faces_raise.subset hv)), o x ε,
          equivalent_underlying_raise_iff.2 (ho x ε)⟩
      | succ i =>
        obtain ⟨S, hS, h, o, ho⟩ := B.exists_isDefectSphere i x ε
        exact ⟨raise (L := L) S, (congrArg (r _) hS :),
          fun v hv => hm.2 (h v (faces_raise.subset hv)), o, equivalent_underlying_raise_iff.2 ho⟩⟩
    have ha : (tail D).adjacency = B.adjacency := funext fun i => funext fun y => funext fun ε => by
      obtain ⟨S, hS⟩ := (B.adjacency i y ε).exists_rep
      exact ((mk_eq_mk_tailSphere_iff D).2 (congrArg (r _) hS :)).symm.trans hS
    refine ⟨D, pointSpheres_ext rfl (heq_of_eq ha) rfl (heq_of_eq ?_)⟩
    refine funext fun x => funext fun ε => funext fun K => propext ⟨?_, ?_⟩
    · rintro ⟨V, hV, rfl⟩
      exact ⟨closedBordism ⟨V.complex, fun v hv => ha ▸ (closedPart V).2 v hv⟩,
        hW'.2 ((hf D x ε V).1 hV), rfl⟩
    · rintro ⟨V, hV, rfl⟩
      exact ⟨closedBordism ⟨V.complex, fun v hv => ha.symm ▸ (closedPart V).2 v hv⟩,
        (hf D x ε _).2 (hW'.1 hV), rfl⟩

end DefectTQFT
