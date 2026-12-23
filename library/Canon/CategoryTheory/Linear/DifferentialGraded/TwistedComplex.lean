import Canon.CategoryTheory.Linear.DifferentialGraded.Shifts

/-!
# Twisted complexes

A twisted complex over an A∞-category `A` is a formal sum `X₁[s₁] ⊕ ⋯ ⊕ Xₙ[sₙ]` of shifts of objects
of `A` with a strictly triangular matrix `δ` of maps of degree one that solves the Maurer–Cartan
equation `μ(δ) + μ(δ, δ) + ⋯ = 0`. The twisted complexes are the objects of an A∞-category. Its maps
are the matrices of maps of `A`, and its operations those of `A` with `δ` filled in everywhere.

## Main definitions

* `CategoryTheory.TwistedComplex`: the twisted complexes of objects of an A∞-category.
* `CategoryTheory.AInfinityCategory.twistedComplexes`: the A∞-category of twisted complexes of
  formal shifts.
-/

universe w u u'

open Quiver

namespace CategoryTheory

open GradedLinearQuiver

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}

section Chains

variable {n : ℕ} {X : Fin n → Q.Obj} (δ : ∀ i j, i < j → Q.homDeg (X i) (X j) 1)
  {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- The sum of the values of `φ` on all paths from `X i` to `X j` that consist of entries of a
strictly triangular matrix `δ`. -/
def chainSum (i j : Fin n) (φ : Path (X i) (X j) → M) : M :=
  (if h : i = j then φ (h ▸ .nil) else 0) +
    ∑ l : Fin n, if h : l < j then chainSum i l (fun c => φ (c.cons ⟨1, δ l j h⟩)) else 0
termination_by j

theorem map_chainSum (f : M →+ N) (i j : Fin n) (φ : Path (X i) (X j) → M) :
    f (chainSum δ i j φ) = chainSum δ i j fun c => f (φ c) := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    rw [chainSum, chainSum, map_add, map_sum, apply_dite f, map_zero]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · exact ih l h _
    · exact map_zero f

theorem chainSum_add (i j : Fin n) (φ ψ : Path (X i) (X j) → M) :
    (chainSum δ i j fun c => φ c + ψ c) = chainSum δ i j φ + chainSum δ i j ψ :=
  (map_chainSum δ (AddMonoidHom.fst M M + AddMonoidHom.snd M M) i j fun c => (φ c, ψ c)).symm.trans
    (congrArg₂ (· + ·) (map_chainSum δ (AddMonoidHom.fst M M) i j _)
      (map_chainSum δ (AddMonoidHom.snd M M) i j _))

theorem chainSum_sum {ι : Type*} (s : Finset ι) (i j : Fin n) (φ : ι → Path (X i) (X j) → M) :
    (chainSum δ i j fun c => ∑ a ∈ s, φ a c) = ∑ a ∈ s, chainSum δ i j (φ a) := by
  have h := map_chainSum δ (∑ a ∈ s, Pi.evalAddMonoidHom (fun _ : ι => M) a) i j fun c a => φ a c
  simp only [AddMonoidHom.finsetSum_apply, Pi.evalAddMonoidHom_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ =>
    map_chainSum δ (Pi.evalAddMonoidHom (fun _ : ι => M) a) i j _

theorem chainSum_zero (i j : Fin n) : (chainSum δ i j fun _ => (0 : M)) = 0 := by
  simpa using chainSum_sum δ (∅ : Finset ℕ) i j fun _ _ => (0 : M)

theorem chainSum_mem (S : AddSubmonoid M) (i j : Fin n) {φ : Path (X i) (X j) → M}
    (h : ∀ c, pathDeg c = c.length → φ c ∈ S) : chainSum δ i j φ ∈ S := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    rw [chainSum]
    refine add_mem ?_ (sum_mem fun l _ => ?_)
    · split_ifs with hij
      · subst hij
        exact h .nil rfl
      · exact zero_mem S
    · split_ifs with hl
      · refine ih l hl fun c hc => h _ ?_
        rw [pathDeg, hc, Path.length_cons, Nat.cast_succ]
      · exact zero_mem S

/-- A path of entries of `δ` that is cut in two consists of two such paths. -/
theorem chainSum_splitSum (i j : Fin n) (H : ∀ Z, Path (X i) Z → Path Z (X j) → M) :
    chainSum δ i j (splitSum H) =
      ∑ l, chainSum δ i l fun c => chainSum δ l j fun c' => H _ c c' := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    have h₁ (l : Fin n) (c : Path (X i) (X l)) : (chainSum δ l j fun c' => H _ c c') =
        (if h : l = j then H _ c (h ▸ .nil) else 0) + ∑ m : Fin n, if h : m < j then
          chainSum δ l m (fun c' => H _ c (c'.cons ⟨1, δ m j h⟩)) else 0 := by
      rw [chainSum]
    simp only [h₁, chainSum_add, Finset.sum_add_distrib, chainSum_sum]
    have h₂ : (∑ l, chainSum δ i l fun c => if h : l = j then H _ c (h ▸ .nil) else 0) =
        chainSum δ i j fun c => H _ c .nil := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [hl, chainSum_zero]
      · simp
    rw [h₂, chainSum, chainSum, add_assoc, Finset.sum_comm, ← Finset.sum_add_distrib]
    congr 1
    · split_ifs with h
      · subst h
        exact splitSum_nil H
      · rfl
    · refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with h
      · simp only [splitSum_cons, chainSum_add]
        rw [ih m h, add_comm]
      · simp [chainSum_zero]

theorem chainSum_splitSum_comm (i j : Fin n) {Y Z : Q.Obj}
    (H : Path (X i) (X j) → ∀ W, Path Y W → Path W Z → M) (t : Path Y Z) :
    (chainSum δ i j fun c => splitSum (H c) t) =
      splitSum (fun W p q => chainSum δ i j fun c => H c W p q) t := by
  simp only [splitSum]
  induction splits t with
  | nil => simp [chainSum_zero]
  | cons a l ih => simp [chainSum_add, ih]

end Chains

/-- A *twisted complex* of objects of an A∞-category `A`: objects `X₁, …, Xₙ` and a strictly
triangular matrix `δ` of maps `Xᵢ → Xⱼ`, `i < j`, of degree one with `μ(δ) + μ(δ, δ) + ⋯ = 0`. -/
structure TwistedComplex (A : AInfinityCategory Q) where
  /-- The number of objects. -/
  size : ℕ
  /-- The objects. -/
  obj : Fin size → Q.Obj
  /-- The twisting element. -/
  δ : ∀ i j, i < j → Q.homDeg (obj i) (obj j) 1
  maurerCartan : ∀ i j, chainSum δ i j A.μ = 0

theorem isInternal_pi {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] (S : ∀ i, ℤ → Submodule k (V i)) (h : ∀ i, DirectSum.IsInternal (S i)) :
    DirectSum.IsInternal fun n => Submodule.pi Set.univ fun i => S i n := by
  classical
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun n => ?_, ?_⟩
  · refine Submodule.disjoint_def.2 fun x hx hx' => funext fun i => ?_
    refine Submodule.disjoint_def.1 ((h i).submodule_iSupIndep n) _ (hx i trivial) ?_
    have hle : Submodule.map (LinearMap.proj i)
        (⨆ (m) (_ : m ≠ n), Submodule.pi Set.univ fun i => S i m) ≤ ⨆ (m) (_ : m ≠ n), S i m := by
      simp only [Submodule.map_iSup]
      exact iSup₂_mono fun m _ => Submodule.map_le_iff_le_comap.2 fun y hy => hy i trivial
    exact hle ⟨x, hx', rfl⟩
  · refine eq_top_iff.2 fun a _ => ?_
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    have hle : Submodule.map (LinearMap.single k V i) (⨆ m, S i m) ≤
        ⨆ m, Submodule.pi Set.univ fun i => S i m := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun m => Submodule.map_le_iff_le_comap.2 fun y hy j _ => ?_
      obtain rfl | hj := eq_or_ne j i
      · simpa using hy
      · simp [hj]
    exact hle ⟨a i, (h i).submodule_iSup_eq_top ▸ trivial, rfl⟩

namespace TwistedComplex

variable {A : AInfinityCategory Q}

variable (A) in
/-- The graded quiver of the twisted complexes of objects of `A`; the maps are matrices. -/
def quiver : GradedLinearQuiver.{w, u} k where
  Obj := TwistedComplex A
  Hom T U := ∀ i : Fin T.size × Fin U.size, Q.Hom (T.obj i.1) (U.obj i.2)
  homDeg T U n := Submodule.pi Set.univ fun i => Q.homDeg (T.obj i.1) (U.obj i.2) n
  isInternal T U := isInternal_pi _ fun i => Q.isInternal (T.obj i.1) (U.obj i.2)

/-- An entry of a homogeneous map of twisted complexes. -/
def entry {T U : (quiver A).Obj} (a : T ⟶ U) (i : Fin T.size × Fin U.size) :
    T.obj i.1 ⟶ U.obj i.2 :=
  ⟨a.1, a.2.1 i, a.2.2 i trivial⟩

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- The sum of the values of `φ` on all paths that arise from a path `a₁, …, aₙ` of maps of twisted
complexes: a path of entries of `δ`, an entry of `a₁`, a path of entries of `δ`, an entry of `a₂`,
and so on. -/
def pathSum {T : (quiver A).Obj} : ∀ {U : (quiver A).Obj}, Path T U → ∀ (i : Fin T.size)
    (j : Fin U.size), (Path (T.obj i) (U.obj j) → M) → M
  | _, .nil, i, j, φ => chainSum T.δ i j φ
  | U, .cons p a, i, j, φ => ∑ l, pathSum p i l.1 fun q => chainSum U.δ l.2 j fun c =>
      φ ((q.cons (entry a l)).comp c)

theorem map_pathSum (f : M →+ N) {T U : (quiver A).Obj} (p : Path T U) (i : Fin T.size)
    (j : Fin U.size) (φ : Path (T.obj i) (U.obj j) → M) :
    f (pathSum p i j φ) = pathSum p i j fun q => f (φ q) := by
  induction p with
  | nil => exact map_chainSum T.δ f i j φ
  | cons p a ih => simp only [pathSum, map_sum, ih, map_chainSum]

section

variable {T U : (quiver A).Obj} (p : Path T U) (i : Fin T.size) (j : Fin U.size)

theorem pathSum_add (φ ψ : Path (T.obj i) (U.obj j) → M) :
    (pathSum p i j fun q => φ q + ψ q) = pathSum p i j φ + pathSum p i j ψ :=
  (map_pathSum (AddMonoidHom.fst M M + AddMonoidHom.snd M M) p i j fun q => (φ q, ψ q)).symm.trans
    (congrArg₂ (· + ·) (map_pathSum (AddMonoidHom.fst M M) p i j _)
      (map_pathSum (AddMonoidHom.snd M M) p i j _))

theorem pathSum_sum {ι : Type*} (s : Finset ι) (φ : ι → Path (T.obj i) (U.obj j) → M) :
    (pathSum p i j fun q => ∑ a ∈ s, φ a q) = ∑ a ∈ s, pathSum p i j (φ a) := by
  have h := map_pathSum (∑ a ∈ s, Pi.evalAddMonoidHom (fun _ : ι => M) a) p i j fun q a => φ a q
  simp only [AddMonoidHom.finsetSum_apply, Pi.evalAddMonoidHom_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ =>
    map_pathSum (Pi.evalAddMonoidHom (fun _ : ι => M) a) p i j _

theorem pathSum_zero : (pathSum p i j fun _ => (0 : M)) = 0 := by
  simpa using pathSum_sum p i j (∅ : Finset ℕ) fun _ _ => (0 : M)

theorem pathSum_mem (S : AddSubmonoid M) {φ : Path (T.obj i) (U.obj j) → M}
    (h : ∀ q, pathDeg q - q.length = pathDeg p - p.length → φ q ∈ S) : pathSum p i j φ ∈ S := by
  induction p with
  | nil => exact chainSum_mem T.δ S i j fun c hc => h c (by rw [hc, sub_self]; rfl)
  | cons p a ih =>
    refine sum_mem fun l _ => ih l.1 fun q hq => chainSum_mem _ S _ _ fun c hc => h _ ?_
    have he : (entry a l).1 = a.1 := rfl
    rw [pathDeg_comp, Path.length_comp, hc]
    simp only [pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one] at hq ⊢
    omega

theorem pathSum_congr {φ ψ : Path (T.obj i) (U.obj j) → M}
    (h : ∀ q, pathDeg q - q.length = pathDeg p - p.length → φ q = ψ q) :
    pathSum p i j φ = pathSum p i j ψ := by
  have hm := pathSum_mem p i j (AddMonoidHom.eqLocusM (AddMonoidHom.fst M M)
    (AddMonoidHom.snd M M)) (φ := fun q => (φ q, ψ q)) h
  exact (map_pathSum (AddMonoidHom.fst M M) p i j _).symm.trans
    (hm.trans (map_pathSum (AddMonoidHom.snd M M) p i j _))

theorem pathSum_splitSum_comm {R : GradedLinearQuiver.{w, u'} k} {Y Z : R.Obj}
    (H : Path (T.obj i) (U.obj j) → ∀ W, Path Y W → Path W Z → M) (t : Path Y Z) :
    (pathSum p i j fun c => splitSum (H c) t) =
      splitSum (fun W x y => pathSum p i j fun c => H c W x y) t := by
  simp only [splitSum]
  induction splits t with
  | nil => simp [pathSum_zero]
  | cons a l ih => simp [pathSum_add, ih]

end

theorem pathSum_comp {T U V W : (quiver A).Obj} (p : Path T U) (a : U ⟶ V) (s : Path V W)
    (i : Fin T.size) (j : Fin W.size) (φ : Path (T.obj i) (W.obj j) → M) :
    pathSum ((p.cons a).comp s) i j φ = ∑ l, pathSum p i l.1 fun q => pathSum s l.2 j fun r =>
      φ ((q.cons (entry a l)).comp r) := by
  induction s with
  | nil => rfl
  | cons s b ih =>
    rw [Path.comp_cons, pathSum]
    simp only [ih, pathSum, pathSum_sum, ← Path.comp_cons, Path.comp_assoc]
    exact Finset.sum_comm

/-- The paths that arise from a path of maps of twisted complexes are cut in two in the same way as
that path. -/
theorem pathSum_splitSum {T U : (quiver A).Obj} (p : Path T U) (i : Fin T.size) (j : Fin U.size)
    (H : ∀ Z, Path (T.obj i) Z → Path Z (U.obj j) → M) :
    pathSum p i j (splitSum H) = splitSum (fun V x y => ∑ l : Fin (TwistedComplex.size V),
      pathSum x i l fun q => pathSum y l j fun r => H _ q r) p := by
  induction p with
  | nil =>
    rw [splitSum_nil]
    exact chainSum_splitSum T.δ i j H
  | cons p a ih =>
    simp only [pathSum, splitSum_comp, chainSum_add, pathSum_add, Finset.sum_add_distrib,
      splitSum_cons]
    congr 1
    · simp only [chainSum_splitSum_comm, ih, pathSum_sum]
      rw [← splitSum_sum]
      congr 1
      funext V x y
      exact Finset.sum_comm
    · simp only [chainSum_splitSum, pathSum_sum]
      exact Finset.sum_comm

/-- An additive function of an entry that is itself a sum of values of the operations. -/
theorem apply_pathSum {T U : (quiver A).Obj} (p : Path T U) (i : Fin T.size) (j : Fin U.size)
    {V : Type*} [AddCommGroup V] (G : (T.obj i ⟶ U.obj j) → V)
    (hG : ∀ (n : ℤ) (f g : Q.homDeg (T.obj i) (U.obj j) n), G ⟨n, f + g⟩ = G ⟨n, f⟩ + G ⟨n, g⟩)
    {n : ℤ} (hn : n = pathDeg p + 2 - p.length) (hx : pathSum p i j A.μ ∈ Q.homDeg _ _ n) :
    G ⟨n, _, hx⟩ = pathSum p i j fun q => G ⟨_, A.μ q, A.μ_mem q⟩ := by
  have h0 : G ⟨n, 0⟩ = 0 := by simpa using hG n 0 0
  let S : AddSubmonoid (Q.Hom (T.obj i) (U.obj j) × V) :=
    { carrier := {x | ∃ h : x.1 ∈ Q.homDeg _ _ n, G ⟨n, x.1, h⟩ = x.2}
      zero_mem' := ⟨zero_mem _, h0⟩
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨add_mem hx hy, (hG n ⟨x.1, hx⟩ ⟨y.1, hy⟩).trans (congrArg₂ _ hx' hy')⟩ }
  let φ (q : Path (T.obj i) (U.obj j)) : Q.Hom (T.obj i) (U.obj j) × V :=
    (A.μ q, G ⟨_, A.μ q, A.μ_mem q⟩)
  obtain ⟨h, h'⟩ : pathSum p i j φ ∈ S := pathSum_mem p i j S fun q hq => by
    have hd : pathDeg q + 2 - q.length = n := by omega
    exact ⟨hd ▸ A.μ_mem q, congrArg G (arrow_ext hd.symm rfl)⟩
  refine Eq.trans ?_ (h'.trans (map_pathSum (AddMonoidHom.snd _ V) p i j φ))
  exact congrArg G (arrow_ext rfl (map_pathSum (AddMonoidHom.fst _ V) p i j φ).symm)

variable (A)

/-- The operations on maps of twisted complexes: the sum `∑ μ(δ, …, δ, a₁, δ, …, δ, a₂, …)` of the
operations of `A` with any number of entries of `δ` filled in before, between and after the maps
`a₁, …, aₙ`. -/
def mu {T U : (quiver A).Obj} (p : Path T U) : (quiver A).Hom T U :=
  fun i => pathSum p i.1 i.2 A.μ

theorem mu_mem {T U : (quiver A).Obj} (p : Path T U) :
    mu A p ∈ (quiver A).homDeg T U (pathDeg p + 2 - p.length) := fun i _ =>
  pathSum_mem p i.1 i.2 (Q.homDeg _ _ _).toAddSubmonoid fun q hq => by
    have h := A.μ_mem q
    rwa [show pathDeg q + 2 - (q.length : ℤ) = pathDeg p + 2 - p.length by omega] at h

theorem relation {T U : (quiver A).Obj} (t : Path T U) :
    insertionSum (fun q => ⟨_, mu A q, mu_mem A q⟩) (mu A) t = 0 := by
  refine funext fun i => ?_
  let H (Z : Q.Obj) (p : Path (T.obj i.1) Z) (q : Path Z (U.obj i.2)) :
      Q.Hom (T.obj i.1) (U.obj i.2) := splitSum (fun _ r s =>
    ((pathDeg p - p.length).negOnePow : ℤ) • A.μ ((p.cons ⟨_, A.μ r, A.μ_mem r⟩).comp s)) q
  have h0 : pathSum t i.1 i.2 (splitSum H) = 0 :=
    (congrArg _ (funext A.relation)).trans (pathSum_zero t i.1 i.2)
  refine Eq.trans ?_ ((pathSum_splitSum t i.1 i.2 H).symm.trans h0)
  let E : (quiver A).Hom T U →+ Q.Hom (T.obj i.1) (U.obj i.2) := Pi.evalAddMonoidHom _ i
  change E (insertionSum (fun q => ⟨_, mu A q, mu_mem A q⟩) (mu A) t) = _
  rw [insertionSum_eq_splitSum, map_splitSum]
  congr 1
  funext Z p q
  rw [map_splitSum]
  simp only [H, pathSum_splitSum, pathSum_splitSum_comm]
  rw [← splitSum_sum]
  congr 1
  funext W r s
  let F : Q.Hom (T.obj i.1) (U.obj i.2) →+ Q.Hom (T.obj i.1) (U.obj i.2) :=
    DistribSMul.toAddMonoidHom _ ((pathDeg p - p.length).negOnePow : ℤ)
  have h₁ (l : Fin (TwistedComplex.size Z) × Fin (TwistedComplex.size W))
      (a : Path (T.obj i.1) (Z.obj l.1)) : (pathSum s l.2 i.2 fun b => A.μ
        ((a.cons (entry ⟨_, mu A r, mu_mem A r⟩ l)).comp b)) =
      pathSum r l.1 l.2 fun q => pathSum s l.2 i.2 fun b =>
        A.μ ((a.cons ⟨_, A.μ q, A.μ_mem q⟩).comp b) :=
    apply_pathSum r l.1 l.2 (fun e => pathSum s l.2 i.2 fun b => A.μ ((a.cons e).comp b))
      (fun n f g => by simp only [A.μ_add, pathSum_add]) rfl _
  have h₂ : E (mu A ((p.cons ⟨_, mu A r, mu_mem A r⟩).comp s)) = _ :=
    pathSum_comp p ⟨_, mu A r, mu_mem A r⟩ s i.1 i.2 A.μ
  rw [map_zsmul, h₂, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← pathSum_sum]
  refine (map_pathSum F p i.1 l _).trans (pathSum_congr p i.1 l fun a ha => ?_)
  refine (map_sum F _ _).trans (Finset.sum_congr rfl fun m _ => (congrArg F (h₁ (l, m) a)).trans ?_)
  simp only [map_pathSum, ha]
  rfl

/-- The A∞-category of the twisted complexes of objects of `A`. -/
def category : AInfinityCategory (quiver A) where
  μ := mu A
  μ_mem := mu_mem A
  μ_nil T := funext fun i => T.maurerCartan i.1 i.2
  μ_add {T U V W n} p f g s := funext fun i => by
    have h (l : Fin U.size × Fin V.size) (q : Path (T.obj i.1) (U.obj l.1))
        (r : Path (V.obj l.2) (W.obj i.2)) : A.μ ((q.cons (entry ⟨n, f + g⟩ l)).comp r) =
          A.μ ((q.cons (entry ⟨n, f⟩ l)).comp r) + A.μ ((q.cons (entry ⟨n, g⟩ l)).comp r) :=
      A.μ_add q ⟨f.1 l, f.2 l trivial⟩ ⟨g.1 l, g.2 l trivial⟩ r
    refine (pathSum_comp p ⟨n, f + g⟩ s i.1 i.2 A.μ).trans ?_
    simp only [h, pathSum_add, Finset.sum_add_distrib, ← pathSum_comp]
    rfl
  μ_smul {T U V W n} p c f s := funext fun i => by
    have h (l : Fin U.size × Fin V.size) (q : Path (T.obj i.1) (U.obj l.1))
        (r : Path (V.obj l.2) (W.obj i.2)) : A.μ ((q.cons (entry ⟨n, c • f⟩ l)).comp r) =
          DistribSMul.toAddMonoidHom _ c (A.μ ((q.cons (entry ⟨n, f⟩ l)).comp r)) :=
      A.μ_smul q c ⟨f.1 l, f.2 l trivial⟩ r
    refine (pathSum_comp p ⟨n, c • f⟩ s i.1 i.2 A.μ).trans ?_
    simp only [h, ← map_pathSum, ← map_sum, ← pathSum_comp]
    rfl
  relation := relation A

end TwistedComplex

/-- The A∞-category of *twisted complexes* over an A∞-category `A`. Its objects are the formal sums
`X₁[s₁] ⊕ ⋯ ⊕ Xₙ[sₙ]` of shifts of objects of `A` with a twisting element. -/
def AInfinityCategory.twistedComplexes (A : AInfinityCategory Q) :
    AInfinityCategory (TwistedComplex.quiver A.shifts) :=
  TwistedComplex.category A.shifts

end CategoryTheory
