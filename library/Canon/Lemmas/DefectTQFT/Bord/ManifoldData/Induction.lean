/-
Defect data of complexes and of manifolds agree when their spheres do.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.SpheresAgree
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.OrientedStratified.TopOriented

/-!
# Defect data by recursion on spheres

If the decorated spheres of all dimensions below `n` agree, defect data of dimension `n` whose
spheres are complexes are the same as those whose spheres are manifolds with smooth strata.

## Main results

* `OrientedStratified.SphereClass.mk_eq_mk_iff`: spheres of the same class are isomorphic.
* `DefectTQFT.existsUnique_equiv_of_spheresAgree`
-/

open OrientedStratified Stratification
open FurtherTheory.PointDefects (raise tail)

noncomputable section

universe u v w

namespace OrientedStratified

section Equivalent

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {L : Fin (n + 1) → Type v} {X Y Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : Decorated C L X} {T : Decorated C L Y} {U : Decorated C L Z}

theorem Decorated.Equivalent.refl (S : Decorated C L X) : S.Equivalent S :=
  ⟨.refl X, fun x => ⟨isOrientedIsoAt_id S.toStratification x, rfl⟩⟩

theorem Decorated.Equivalent.symm (h : S.Equivalent T) : T.Equivalent S := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k.symm, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := k.surjective y
  exact ⟨(hk x).1.of_comp_right ((isOrientedIsoAt_id _ x).congr (.of_forall k.symm_apply_apply)),
    by rw [k.symm_apply_apply]; exact (hk x).2.symm⟩

theorem Decorated.Equivalent.trans (h : S.Equivalent T) (h' : T.Equivalent U) : S.Equivalent U := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  exact ⟨k.trans l, fun x => ⟨(hk x).1.comp (hl (k x)).1, (hl _).2.trans (hk x).2⟩⟩

theorem Decorated.Equivalent.rev (h : S.Equivalent T) : S.rev.Equivalent T.rev :=
  h.imp fun _ hk x => ⟨(hk x).1.rev, (hk x).2⟩

/-- Spheres of the same class are isomorphic. -/
theorem SphereClass.mk_eq_mk_iff {L : Fin (n + 1) → Type v}
    {N : Set (Decorated fullSpace L (Euc n))} {S T : modelledSpheres N} :
    (Quot.mk _ S : SphereClass N) = Quot.mk _ T ↔ S.1.Equivalent T.1 :=
  have he : Equivalence fun S T : modelledSpheres N => S.1.Equivalent T.1 :=
    ⟨fun S => .refl S.1, .symm, .trans⟩
  ⟨fun h => he.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

end Equivalent

/-- Reversing all orientations reverses coordinates. -/
theorem Stratification.HasTopCoordinates.rev {C : ∀ j, Set (Fin j → ℝ)} {n j : ℕ} {X : Type w}
    [TopologicalSpace X] {M : Stratification C n X} {σ : ℤˣ} {q : X → Fin j → ℝ} {x : X}
    (h : M.HasTopCoordinates j σ q x) : M.rev.HasTopCoordinates j (-σ) q x := by
  obtain ⟨hx, c, hc, hxc, g, hg, hq⟩ := h
  refine ⟨hx, _, MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid hc, ⟨hxc, trivial⟩, g,
    ?_, hq⟩
  have hs : -σ * (-1 * (c ⟨x, hx⟩).1) = σ * (c ⟨x, hx⟩).1 := by simp
  exact hs.symm ▸ hg

end OrientedStratified

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ}

/-- Reversing all orientations keeps triangulations. -/
theorem StratifiedComplex.IsDecoratedTriangulation.reverse {C : ∀ j, Set (Fin j → ℝ)}
    {L : Fin (n + 1) → Type v} {X : Type u} [TopologicalSpace X] {P : StratifiedComplex L 0}
    {M : Decorated C L X} {h : P.Space ≃ₜ X} (hP : P.IsDecoratedTriangulation M h) :
    P.reverse.IsDecoratedTriangulation M.rev h where
  labelAt_eq := hP.labelAt_eq
  hasTopCoordinates {k s} hs ht x hx := by
    have h' := (hP.hasTopCoordinates hs (isTop_reverse.1 ht) hx).rev
    rw [← orient_reverse (isTop_reverse.1 ht)] at h'
    exact h'

/-- Isomorphic complexes have isomorphic underlying manifolds. -/
theorem StratifiedComplex.Equivalent.underlying {L : Fin (n + 1) → Type u} {c : ℕ}
    {P Q : StratifiedComplex L c} (h : Equivalent P Q) : Equivalent P.underlying Q.underlying := by
  have hf : ∀ R : StratifiedComplex L c, R.underlying.faces = R.faces := fun R => by
    ext s
    simp [mem_faces, StratifiedComplex.underlying]
  have ht : ∀ (R : StratifiedComplex L c) s, R.underlying.IsTop s →
      R.IsTop s ∧ R.underlying.orient s = R.orient s := fun R s hs => by
    refine ⟨?_, if_pos hs⟩
    obtain ⟨x, hx, hc⟩ := hs
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    have h1 := R.card_le hy
    have h2 := y.1.is_le
    refine ⟨y, hy, ?_⟩
    simp only [Fin.val_last] at hc
    omega
  refine h.map fun e => FurtherTheory.PointDefects.isoOfFaces e (hf P) (hf Q)
    (fun s hs t ht _ => ?_) (ht P) (ht Q)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
  simp [StratifiedComplex.underlying, hx, hy]

/-- Being a sphere of given data does not depend on the triangulation. -/
theorem DefectData.IsSphere.of_equivalent {D : DefectData.{u} n} {P Q : StratifiedComplex D.Label 0}
    (hQ : D.IsSphere Q) (h : Equivalent P Q) : D.IsSphere P :=
  ⟨(FurtherTheory.PointDefects.hasInvariantModels D 0).of_equivalent h hQ.1,
    hQ.2.imp fun _ ho => equivalence_equivalent.trans h.underlying ho⟩

/-- The complexes around a point are spheres of the data for the strata of positive dimension. -/
theorem isSphere_tail {D : DefectData.{u} (n + 1)} {x : D.Label 0} {ε : ℤˣ}
    {P : StratifiedComplex (tail D).Label 0} (h : Class.mk (raise P) = D.adjacency 0 x ε) :
    (tail D).IsSphere P := by
  obtain ⟨S, hS, hm, o, he⟩ := D.exists_isDefectSphere 0 x ε
  obtain ⟨Q, rfl⟩ := FurtherTheory.PointDefects.exists_raise_eq S
  have hQ : (tail D).IsSphere Q :=
    ⟨fun v hv => FurtherTheory.PointDefects.isModelledAt_tail_iff.2
      (hm v (FurtherTheory.PointDefects.faces_raise.superset hv)), o,
      FurtherTheory.PointDefects.equivalent_underlying_raise_iff.1 he⟩
  exact hQ.of_equivalent (FurtherTheory.PointDefects.equivalent_raise.1
    (class_mk_eq_mk_iff.1 (h.trans hS.symm)))

/-- In all dimensions below `n`, the spheres of data that triangulate one another agree. -/
def SpheresAgreeBelow (n : ℕ) : Prop :=
  ∀ m < n, ∀ (D : DefectData.{u} m) F, D.IsTriangulationOf F → SpheresAgree D F

/-- The adjacency maps that the data triangulate are determined by them. -/
theorem DefectData.IsTriangulationOf.unique (H : SpheresAgreeBelow.{u} n) {D : DefectData.{u} n}
    {F F' : (adjacencyLevel n).Maps D.Label} (h : D.IsTriangulationOf F)
    (h' : D.IsTriangulationOf F') : F = F' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨F, f, hf⟩ := F
    obtain ⟨F', f', hf'⟩ := F'
    obtain rfl : F = F' := ih (fun m hm => H m (hm.trans n.lt_succ_self)) h.1 h'.1
    obtain rfl : f = f' := funext fun x => funext fun ε => by
      obtain ⟨P, M, k, hP, hM, hk⟩ := h.2 x ε
      obtain ⟨P', M', k', hP', hM', hk'⟩ := h'.2 x ε
      refine hM.symm.trans ((SphereClass.mk_eq_mk_iff.2 ?_).trans hM')
      exact ((H n n.lt_succ_self _ _ h.1).equivalent_iff (isSphere_tail hP) (isSphere_tail hP')
        M.2.2.2.1 M'.2.2.2.1 hk hk').1 (FurtherTheory.PointDefects.equivalent_raise.1
          (class_mk_eq_mk_iff.1 (hP.trans hP'.symm)))
    rfl

/-- All data triangulate some adjacency maps. -/
theorem DefectData.exists_isTriangulationOf (H : SpheresAgreeBelow.{u} n) (D : DefectData.{u} n) :
    ∃ F, D.IsTriangulationOf F := by
  induction n with
  | zero => exact ⟨⟨⟩, trivial⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih (fun m hm => H m (hm.trans n.lt_succ_self)) (tail D)
    have hs := H n n.lt_succ_self _ _ hF
    have key : ∀ (x : D.Label 0) (ε : ℤˣ), ∃ (P : StratifiedComplex (tail D).Label 0)
        (M : modelledSpheres ((adjacencyLevel n).models F)) (h : P.Space ≃ₜ UnitSphere n),
        Class.mk (raise P) = D.adjacency 0 x ε ∧ P.IsDecoratedTriangulation M.1 h := fun x ε => by
      obtain ⟨S, hS, -⟩ := D.exists_isDefectSphere 0 x ε
      obtain ⟨P, rfl⟩ := FurtherTheory.PointDefects.exists_raise_eq S
      obtain ⟨M, hM, h, hP⟩ := hs.exists_manifold P (isSphere_tail hS)
      exact ⟨P, ⟨M, hM⟩, h, hS, hP⟩
    choose P M k hP hk using key
    refine ⟨⟨F, fun x ε => Quot.mk _ (M x ε), fun x => ⟨M x 1, M x (-1), rfl, rfl, ?_⟩⟩, hF,
      fun x ε => ⟨P x ε, M x ε, k x ε, hP x ε, rfl, hk x ε⟩⟩
    have hr : Class.mk (raise (P x 1).reverse) = D.adjacency 0 x (-1) :=
      (congrArg Class.mk FurtherTheory.PointDefects.reverse_raise.symm).trans
        ((congrArg Class.reverse (hP x 1)).trans (D.adjacency_neg 0 x).symm)
    exact (hs.equivalent_iff (isSphere_tail hr) (isSphere_tail (hP x (-1)))
      (isTopOriented_of_forall fun y => ((M x 1).2.2.2.1.topOrientedAt y).rev)
      (M x (-1)).2.2.2.1 (hk x 1).reverse (hk x (-1))).1
      (FurtherTheory.PointDefects.equivalent_raise.1
        (class_mk_eq_mk_iff.1 (hr.trans (hP x (-1)).symm)))

/-- Data with given labels are determined by the adjacency maps that they triangulate. -/
theorem adjacency_unique (H : SpheresAgreeBelow.{u} n) {L : Fin (n + 1) → Type u}
    {a a' hn he hn' he'} {F : (adjacencyLevel n).Maps L}
    (h : DefectData.IsTriangulationOf ⟨L, a, hn, he⟩ F)
    (h' : DefectData.IsTriangulationOf ⟨L, a', hn', he'⟩ F) : a = a' := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    have ha : (tail ⟨L, a, hn, he⟩).adjacency = (tail ⟨L, a', hn', he'⟩).adjacency :=
      ih (fun m hm => H m (hm.trans n.lt_succ_self)) h.1 h'.1
    refine funext fun i => funext fun x => funext fun ε => ?_
    induction i using Fin.cases with
    | zero =>
      obtain ⟨P, M, k, hP, hM, hk⟩ := h.2 x ε
      obtain ⟨P', M', k', hP', hM', hk'⟩ := h'.2 x ε
      have hs : (tail ⟨L, a, hn, he⟩).IsSphere P' :=
        ⟨fun v hv => ha.symm ▸ (isSphere_tail hP').1 v hv, (isSphere_tail hP').2⟩
      exact hP.symm.trans ((class_mk_eq_mk_iff.2 (FurtherTheory.PointDefects.equivalent_raise.2
        (((H n n.lt_succ_self _ _ h.1).equivalent_iff (isSphere_tail hP) hs M.2.2.2.1 M'.2.2.2.1
          hk hk').2 (SphereClass.mk_eq_mk_iff.1 (hM.trans hM'.symm))))).trans hP')
    | succ i =>
      exact ((FurtherTheory.PointDefects.mk_eq_mk_tailSphere_iff ⟨L, a, hn, he⟩).1 rfl).symm.trans
        ((FurtherTheory.PointDefects.mk_eq_mk_tailSphere_iff ⟨L, a', hn', he'⟩).1
          (congrFun (congrFun (congrFun ha i) x) ε))

/-- Data for the strata of positive dimension and a sphere of them for each label of points give
data with these spheres around points. -/
theorem exists_tail_eq {L : Fin (n + 2) → Type u} {a hn he}
    (P : L 0 → StratifiedComplex (fun i : Fin (n + 1) => L i.succ) 0)
    (hP : ∀ x, DefectData.IsSphere ⟨_, a, hn, he⟩ (P x)) : ∃ a' hn' he',
      (tail ⟨L, a', hn', he'⟩).adjacency = a ∧ ∀ x, a' 0 x 1 = Class.mk (raise (P x)) := by
  let r : ∀ {c}, Class (fun i : Fin (n + 1) => L i.succ) c → Class L (c + 1) :=
    Quot.map raise fun _ _ => FurtherTheory.PointDefects.equivalent_raise.2
  have hr : ∀ {c} {S : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c} {K},
      Class.mk S = K ↔ Class.mk (raise S) = r K := fun {c S K} => by
    obtain ⟨T⟩ := K
    exact class_mk_eq_mk_iff.trans (FurtherTheory.PointDefects.equivalent_raise.symm.trans
      class_mk_eq_mk_iff.symm)
  have hrr : ∀ {c} (K : Class (fun i : Fin (n + 1) => L i.succ) c),
      r K.reverse = (r K).reverse := by
    rintro c ⟨T⟩
    exact congrArg Class.mk FurtherTheory.PointDefects.reverse_raise.symm
  let b₀ (x : L 0) (ε : ℤˣ) : Class L 1 :=
    if ε = 1 then .mk (raise (P x)) else .mk (raise (P x)).reverse
  have h₁ : ∀ x, b₀ x 1 = .mk (raise (P x)) := fun x => if_pos rfl
  have h₂ : ∀ x, b₀ x (-1) = .mk (raise (P x)).reverse := fun x => if_neg (by decide)
  let b : ∀ i : Fin (n + 1), L i.castSucc → ℤˣ → Class L (i + 1) :=
    Fin.cases b₀ fun i y ε => r (a i y ε)
  have hb : ∀ i x, b i x (-1) = (b i x 1).reverse := fun i x => by
    induction i using Fin.cases with
    | zero => exact (h₂ x).trans (congrArg Class.reverse (h₁ x).symm)
    | succ i => exact (congrArg r (hn i x)).trans (hrr _)
  have hm : ∀ {c} {S : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c} {v},
      IsModelledAt a S v → IsModelledAt b (raise S) v :=
    (FurtherTheory.PointDefects.isModelledAt_raise_iff (fun i y ε S => hr) hb).2
  have hs : ∀ x, IsDefectSphere b (i := 0) (raise (P x)) := fun x =>
    ⟨fun v hv => hm ((hP x).1 v (FurtherTheory.PointDefects.faces_raise.subset hv)),
      (hP x).2.imp fun _ => FurtherTheory.PointDefects.equivalent_underlying_raise_iff.2⟩
  have hbe : ∀ (i : Fin (n + 1)) (x : L i.castSucc) (ε : ℤˣ), ∃ S : StratifiedComplex L (i + 1),
      Class.mk S = b i x ε ∧ IsDefectSphere b (i := i) S := fun i x ε => by
    induction i using Fin.cases with
    | zero =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, (h₁ x).symm, hs x⟩
      · exact ⟨_, (h₂ x).symm, (hs x).reverse⟩
    | succ i =>
      obtain ⟨S, hS, h, ho⟩ := he i x ε
      exact ⟨raise S, hr.1 hS,
        fun v hv => hm (h v (FurtherTheory.PointDefects.faces_raise.subset hv)),
        ho.imp fun _ => FurtherTheory.PointDefects.equivalent_underlying_raise_iff.2⟩
  refine ⟨b, hb, hbe, funext fun i => funext fun x => funext fun ε => ?_, h₁⟩
  exact hr.2 ((FurtherTheory.PointDefects.mk_eq_mk_tailSphere_iff ⟨L, b, hb, hbe⟩).1 rfl)

/-- All adjacency maps are triangulated by some data with the same labels. -/
theorem exists_adjacency (H : SpheresAgreeBelow.{u} n) {L : Fin (n + 1) → Type u}
    (F : (adjacencyLevel n).Maps L) :
    ∃ a hn he, DefectData.IsTriangulationOf ⟨L, a, hn, he⟩ F := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, trivial⟩
  | succ n ih =>
    obtain ⟨F, f, hf⟩ := F
    obtain ⟨a, hn, he, h⟩ := ih (fun m hm => H m (hm.trans n.lt_succ_self)) F
    have hs := H n n.lt_succ_self _ _ h
    have hf' := hf
    choose S T hS hT hST using hf'
    choose P hP k hk using fun x => hs.exists_complex _ (S x).2
    choose Q hQ l hl using fun x => hs.exists_complex _ (T x).2
    obtain ⟨b, hb, hbe, ha, hb1⟩ := exists_tail_eq P hP
    obtain rfl := ha
    refine ⟨b, hb, hbe, h, fun x ε => ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨P x, S x, k x, (hb1 x).symm, hS x, hk x⟩
    · have hr : Class.mk (raise (P x).reverse) = b 0 x (-1) :=
        (congrArg Class.mk FurtherTheory.PointDefects.reverse_raise.symm).trans
          ((congrArg Class.reverse (hb1 x).symm).trans (hb 0 x).symm)
      refine ⟨Q x, T x, l x, Eq.trans ?_ hr, hT x, hl x⟩
      exact class_mk_eq_mk_iff.2 (FurtherTheory.PointDefects.equivalent_raise.2
        (equivalence_equivalent.symm ((hs.equivalent_iff
          (isSphere_tail (D := ⟨L, b, hb, hbe⟩) hr) (hQ x)
          (isTopOriented_of_forall fun y => ((S x).2.2.2.1.topOrientedAt y).rev) (T x).2.2.2.1
          (hk x).reverse (hl x)).2 (hST x))))

/-- If the decorated spheres of all dimensions below `n` agree, exactly one bijection takes defect
data with a label in dimension `n` to data with the same labels whose spheres are triangulated by
the given ones. -/
theorem existsUnique_equiv_of_spheresAgree (H : SpheresAgreeBelow.{u} n) :
    ∃! e : {D : DefectData.{u} n // Nonempty (D.Label (Fin.last n))} ≃ ManifoldDefectData.{u} n,
      ∀ D, (e D).Label = D.1.Label ∧
        ∀ F, D.1.IsTriangulationOf F ↔ e D = ⟨D.1.Label, D.2, F⟩ := by
  choose F hF using DefectData.exists_isTriangulationOf H
  refine ⟨.ofBijective (fun D => ⟨D.1.Label, D.2, F D.1⟩) ⟨?_, ?_⟩, fun D => ⟨rfl, fun G =>
    ⟨fun hG => ?_, fun hG => ?_⟩⟩, fun e he => Equiv.ext fun D => ?_⟩
  · rintro ⟨D, hD⟩ ⟨D', hD'⟩ h
    have h₁ := hF D
    have h₂ := hF D'
    obtain ⟨hL, hFF⟩ := ManifoldDefectData.mk.inj h
    dsimp only at hL hFF h₁ h₂
    generalize F D = G at hFF h₁
    generalize F D' = G' at hFF h₂
    obtain ⟨L, a, hn, he⟩ := D
    obtain ⟨L', a', hn', he'⟩ := D'
    obtain rfl : L = L' := hL
    obtain rfl := eq_of_heq hFF
    obtain rfl := adjacency_unique H h₁ h₂
    rfl
  · rintro ⟨L, hL, G⟩
    obtain ⟨a, hn, he, h⟩ := exists_adjacency H G
    exact ⟨⟨⟨L, a, hn, he⟩, hL⟩, congrArg (ManifoldDefectData.mk L hL) ((hF _).unique H h)⟩
  · exact congrArg (ManifoldDefectData.mk D.1.Label D.2) ((hF _).unique H hG)
  · exact eq_of_heq (ManifoldDefectData.mk.inj hG).2 ▸ hF D.1
  · exact ((he D).2 _).1 (hF D.1)

end DefectTQFT

end
