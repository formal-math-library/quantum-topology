import Canon.Lemmas.ComplementaryLemmas.SphereClass.HomotopyGroup
import Canon.Lemmas.ComplementaryLemmas.SphereClass.Smash
import Canon.Lemmas.SingularHomology.SphereTopology

/-!
# Multiplicative sphere classes

The collapses of cubes to spheres make the sphere of dimension `n + m` the smash product of those of
dimensions `n` and `m`. In a theory with linear boundary maps all spheres have sphere classes that
are compatible with these smash products.

* `ComplementaryLemmas.SphereClass.exists_isSphereSmash`
* `ComplementaryLemmas.SphereClass.exists_multiplicative_isSphereClass`
-/

universe u

open CategoryTheory Opposite TopPair GenLoop Topology
open scoped unitInterval Topology.Homotopy

namespace ComplementaryLemmas.SphereClass

section Collapse

variable {S S' S'' : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace S'']
  {s : S} {s' : S'} {s'' : S''} {n m : ℕ} {c : Ω^ (Fin (n + 1)) S s} {c' : Ω^ (Fin (m + 1)) S' s'}
  {c'' : Ω^ (Fin (n + 1 + (m + 1))) S'' s''}

/-- A point of a product of cubes lies on the boundary if and only if a coordinate does. -/
theorem append_mem_boundary_iff {n m : ℕ} (u : Fin n → I) (v : Fin m → I) :
    Fin.append u v ∈ Cube.boundary (Fin (n + m)) ↔
      v ∈ Cube.boundary (Fin m) ∨ u ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact .inr ⟨i, by simpa using hi⟩
    | right i => exact .inl ⟨i, by simpa using hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    exacts [⟨Fin.natAdd n i, by simpa using hi⟩, ⟨Fin.castAdd m i, by simpa using hi⟩]

/-- A point of the cube goes to the base point if and only if it lies on the boundary. -/
theorem apply_eq_iff (hc : IsCollapse c) (u : Fin (n + 1) → I) :
    c u = s ↔ u ∈ Cube.boundary (Fin (n + 1)) :=
  ⟨hc.mem_boundary, c.2 u⟩

/-- The smash product of two spheres is a sphere. -/
theorem exists_isSmash [T2Space S] [T2Space S'] (hc : IsCollapse c) (hc' : IsCollapse c')
    (hc'' : IsCollapse c'') : ∃ κ : C(S × S', S''),
      (∀ u v, κ (c u, c' v) = c'' (Fin.append u v)) ∧ IsSmash κ s s' s'' := by
  let Q : C((Fin (n + 1) → I) × (Fin (m + 1) → I), S × S') := c.1.prodMap c'.1
  have hQs : Function.Surjective Q := hc.surjective.prodMap hc'.surjective
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  let F : C((Fin (n + 1) → I) × (Fin (m + 1) → I), S'') :=
    c''.1.comp ⟨fun p => Fin.append p.1 p.2, Fin.continuous_append _ _⟩
  have hfac : Function.FactorsThrough F Q := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    have hu : c u = c u' := congrArg Prod.fst h
    have hv : c' v = c' v' := congrArg Prod.snd h
    have key {u v} (h : v ∈ Cube.boundary (Fin (m + 1)) ∨ u ∈ Cube.boundary (Fin (n + 1))) :
        F (u, v) = s'' := c''.2 _ ((append_mem_boundary_iff u v).2 h)
    rcases hc.mem_boundary_or_eq u u' hu with ⟨h₁, h₂⟩ | rfl
    · exact (key (.inr h₁)).trans (key (.inr h₂)).symm
    rcases hc'.mem_boundary_or_eq v v' hv with ⟨h₁, h₂⟩ | rfl
    · exact (key (.inl h₁)).trans (key (.inl h₂)).symm
    rfl
  have hκ (u v) : hQ.lift F hfac (c u, c' v) = c'' (Fin.append u v) :=
    congrArg (fun f : C(_, S'') => f (u, v)) (hQ.lift_comp F hfac)
  refine ⟨hQ.lift F hfac, hκ, fun w => ?_, fun p => ?_, fun p q => ?_⟩
  · obtain ⟨t, rfl⟩ := hc''.surjective w
    refine ⟨(c fun i => t (Fin.castAdd _ i), c' fun i => t (Fin.natAdd _ i)), (hκ _ _).trans ?_⟩
    exact congrArg c'' (Fin.append_castAdd_natAdd)
  · obtain ⟨⟨u, v⟩, rfl⟩ := hQs p
    exact (Eq.congr_left (hκ u v)).trans ((apply_eq_iff hc'' _).trans
      ((append_mem_boundary_iff u v).trans
        (or_congr (apply_eq_iff hc' v) (apply_eq_iff hc u)).symm))
  · obtain ⟨⟨u, v⟩, rfl⟩ := hQs p
    obtain ⟨⟨u', v'⟩, rfl⟩ := hQs q
    intro h h'
    have e : c'' (Fin.append u v) = c'' (Fin.append u' v') :=
      (hκ u v).symm.trans (h.trans (hκ u' v'))
    rcases hc''.mem_boundary_or_eq _ _ e with ⟨h₁, -⟩ | h₁
    · exact absurd ((hκ u v).trans (c''.2 _ h₁)) h'
    · obtain ⟨rfl, rfl⟩ : u = u' ∧ v = v' :=
        ⟨funext fun i => by simpa using congrFun h₁ (Fin.castAdd _ i),
          funext fun i => by simpa using congrFun h₁ (Fin.natAdd _ i)⟩
      rfl

end Collapse

open SphereCollapse

/-- The map `κ` collapses the product of two spheres to a sphere in the way in which the collapses
of the cubes do. -/
def IsSphereSmash {n m : ℕ} (κ : C(Sph (n + 1) × Sph (m + 1), Sph (n + 1 + (m + 1)))) : Prop :=
  ∀ u v, κ (collapse (n + 1) u, collapse (m + 1) v) = collapse (n + 1 + (m + 1)) (Fin.append u v)

/-- There is such a map. -/
theorem exists_isSphereSmash (n m : ℕ) :
    ∃ κ : C(Sph (n + 1) × Sph (m + 1), Sph (n + 1 + (m + 1))), IsSphereSmash κ ∧
      IsSmash κ (northPole (n + 1)) (northPole (m + 1)) (northPole (n + 1 + (m + 1))) :=
  exists_isSmash (isCollapse_collapse n) (isCollapse_collapse m) (isCollapse_collapse (n + 1 + m))

/-- There is only one. -/
theorem IsSphereSmash.eq {n m : ℕ} {κ κ' : C(Sph (n + 1) × Sph (m + 1), Sph (n + 1 + (m + 1)))}
    (hκ : IsSphereSmash κ) (hκ' : IsSphereSmash κ') : κ = κ' := by
  ext1 ⟨x, y⟩
  obtain ⟨u, rfl⟩ := (isCollapse_collapse n).surjective x
  obtain ⟨v, rfl⟩ := (isCollapse_collapse m).surjective y
  exact (hκ u v).trans (hκ' u v).symm

variable {E : MultiplicativeCohomologyTheory.{u}}

/-- There are sphere classes that are compatible with the smash products of spheres. -/
theorem exists_multiplicative_isSphereClass (hE : IsBoundaryLinear E) :
    ∃ ι : ∀ n : ℕ, (incl.op ⋙ E.A (n + 1 : ℕ)).obj (op (times pt (Sph (n + 1)))),
      (∀ n, IsSphereClass E (northPole (n + 1)) (ι n)) ∧
      ∀ (m n : ℕ) (κ : C(Sph (n + 1) × Sph (m + 1), Sph (n + 1 + (m + 1)))), IsSphereSmash κ →
        pull E.toCohomologyTheory _ (smashMap κ) (ι (n + 1 + m)) =
          cross E (times pt (Sph (n + 1))) (by push_cast; ring) (ι m) (ι n) := by
  let T (n : ℕ) := {ι : (incl.op ⋙ E.A (n + 1 : ℕ)).obj (op (times pt (Sph (n + 1)))) //
    IsSphereClass E (northPole (n + 1)) ι}
  have hT (n : ℕ) : ∃ ι, IsSphereClass E (northPole (n + 1)) ι :=
    exists_isSphereClass_northPole hE n
  obtain ⟨ι₁, hι₁⟩ := hT 0
  have step (n : ℕ) (x : T n) : ∃ y : T (n + 1),
      ∀ κ : C(Sph (n + 1) × Sph (0 + 1), Sph (n + 1 + (0 + 1))), IsSphereSmash κ →
        pull E.toCohomologyTheory _ (smashMap κ) y.1 =
          cross E (times pt (Sph (n + 1))) (by push_cast; ring) ι₁ x.1 := by
    obtain ⟨κ₀, hκ₀, hs⟩ := exists_isSphereSmash n 0
    obtain ⟨ι₀, hι₀⟩ := hT (n + 1)
    have := EuclideanSpace.pathConnectedSpace_sphere 0
    have hn (k : ℕ) : Nontrivial (Sph k) :=
      ⟨northPole k, -northPole k, ne_neg_of_mem_unit_sphere ℝ _⟩
    obtain ⟨y, hy, hy'⟩ := hs.exists_isSphereClass
      (fun a => Metric.contractibleSpace_sphere_compl_singleton a)
      (fun a => Metric.contractibleSpace_sphere_compl_singleton a) x.2 hι₁ hι₀
      (by push_cast; ring)
    exact ⟨⟨y, hy⟩, fun κ hκ => hκ.eq hκ₀ ▸ hy'⟩
  choose F hF using step
  let f (n : ℕ) : T n := Nat.rec ⟨ι₁, hι₁⟩ F n
  refine ⟨fun n => (f n).1, fun n => (f n).2, fun m => ?_⟩
  induction m with
  | zero => exact fun n κ hκ => hF n (f n) κ hκ
  | succ m ih =>
    intro n κ hκ
    obtain ⟨κ₁, hκ₁, -⟩ := exists_isSphereSmash m 0
    obtain ⟨κ₂, hκ₂, -⟩ := exists_isSphereSmash n m
    obtain ⟨κ₃, hκ₃, -⟩ := exists_isSphereSmash (n + 1 + m) 0
    have hs : IsSmash κ (northPole (n + 1)) (northPole (m + 2)) (northPole (n + 1 + (m + 2))) := by
      obtain ⟨κ', hκ', hs⟩ := exists_isSphereSmash n (m + 1)
      exact hκ.eq hκ' ▸ hs
    obtain ⟨z, hz⟩ := hs.exists_cross_cross_eq (f n).2 (f (m + 1)).2 (by push_cast; ring)
      (f (n + 1 + (m + 1))).1 (f (n + 1 + (m + 1))).2.pull_slice
    have hassoc (x : Sph (n + 1)) (y : Sph (m + 1)) (t : Sph 1) :
        κ (x, κ₁ (y, t)) = κ₃ (κ₂ (x, y), t) := by
      obtain ⟨u, rfl⟩ := (isCollapse_collapse n).surjective x
      obtain ⟨v, rfl⟩ := (isCollapse_collapse m).surjective y
      obtain ⟨w, rfl⟩ := (isCollapse_collapse 0).surjective t
      rw [hκ₁ v w, hκ₂ u v]
      let uv := Fin.append u v
      exact (hκ u (Fin.append v w)).trans ((hκ₃ uv w).trans
        (congrArg (collapse (n + 1 + m + 1 + 1)) (Fin.append_assoc u v w))).symm
    have e : timesSmash (times pt.{u} (Sph (n + 1))) κ₁ ≫ smashMap κ =
        timesMap (smashMap κ₂) (Sph 1) ≫ smashMap κ₃ :=
      TopCat.hom_ext (ContinuousMap.ext fun x => Prod.ext rfl (hassoc _ _ _))
    have h₁ := (pull_pull E.toCohomologyTheory _ _ _ (f (n + 1 + (m + 1))).1).trans
      ((congrArg (fun q => pull E.toCohomologyTheory _ q (f (n + 1 + (m + 1))).1) e).trans
        ((pull_pull E.toCohomologyTheory _ _ _ (f (n + 1 + (m + 1))).1).symm.trans
          (congrArg (pull E.toCohomologyTheory _ (timesMap (smashMap κ₂) (Sph 1)))
            (hF (n + 1 + m) (f (n + 1 + m)) κ₃ hκ₃))))
    have h₂ := h₁.trans ((pull_timesMap_cross (smashMap κ₂) _ ι₁ _).trans
      (congrArg (cross E _ (by push_cast; ring) ι₁) (ih n κ₂ hκ₂)))
    have h₃ := (congrArg (pull E.toCohomologyTheory _ (timesSmash _ κ₁)) hz.symm).trans
      (pull_timesSmash_cross (times pt.{u} (Sph (n + 1))) (l := (n + 1 + m + 1 : ℕ)) _ _
        (by push_cast; ring) (by push_cast; ring) (hF m (f m) κ₁ hκ₁) _)
    have h₄ := (f m).2.injective_cross (times pt.{u} (Sph (n + 1))) _
      (hι₁.injective_cross (times (times pt.{u} (Sph (n + 1))) (Sph (m + 1))) _ (h₃.symm.trans h₂))
    exact hz.symm.trans (congrArg _ h₄)

end ComplementaryLemmas.SphereClass
