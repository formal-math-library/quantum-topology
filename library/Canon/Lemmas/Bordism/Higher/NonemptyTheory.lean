import Canon.Bordism.Higher.BoundaryTheory
import Canon.HigherCat.DwyerKan
import Canon.Lemmas.Bordism.Higher.NonemptyFibre
import Canon.Lemmas.Bordism.Higher.ShiftInclusion
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.GammaMonoidZero

/-!
# The field theory that records whether a closed manifold is empty

With no direction, the `Γ`-object of bordisms with an `(X, E)`-structure is the space of closed
manifolds of dimension `n` with such a structure under disjoint union, and the `Γ`-object of
bordisms with coloured boundary is the space of compact manifolds with boundary.  An idempotent
element `c` of a commutative monoid `M` gives a symmetric monoidal functor from each of them to
`M`, regarded as a symmetric monoidal higher category with only identity morphisms: a manifold
goes to `c` when it is not empty and to `0` when it is empty.  A family of such manifolds over
the extended simplex that is not empty has a point over every parameter, so the rule is
compatible with the spatial structure maps, and `c + c = c` makes it compatible with disjoint
unions.  These functors are non-constant test objects in the setting of a symmetric monoidal
complete target: the functor on the manifolds with boundary restricts to the functor on the
closed manifolds, whatever positive amount the inclusion shifts them into the half-space, and
to the zero functor when they are shifted to the other side.

## Main definitions and results

* `HigherBord.nonemptyTuple c G`: the tuple with entry `c` where the set is not empty.
* `HigherBord.PBordStrGamma.nonemptyTrans F E n c hc`,
  `HigherBord.PBordStrBdryGamma.nonemptyTrans F E n c hc`: the two maps of `Γ`-objects.
* `HigherBord.PBordStrBdryGamma.inclusion_comp_nonemptyTrans`,
  `HigherBord.PBordStrBdryGamma.inclusionAt_comp_nonemptyTrans_of_pos`,
  `HigherBord.PBordStrBdryGamma.inclusionAt_comp_nonemptyTrans_of_neg`: their restrictions.
* `HigherCat.symmMonoidalFun.app_eq_of_isEquivalentObj_ofNatTrans`: equivalent functors of
  natural transformations to a commutative monoid with no direction agree on objects.
-/

open CategoryTheory Simplicial Opposite Bundle

namespace HigherBord

open HigherCat

section Tuple

variable {M : Type} [AddCommMonoid M] {m m' : ℕ}

/-- The tuple of elements of a commutative monoid that records which sets of a tuple of sets are
not empty: its entry is `c` where the set is not empty and `0` where it is empty. -/
noncomputable def nonemptyTuple (c : M) {α : Type*} (G : Fin m → Set α) : Fin m → M :=
  fun β => open Classical in if (G β).Nonempty then c else 0

/-- The tuple that records which sets are not empty depends only on which sets are not empty. -/
theorem nonemptyTuple_congr (c : M) {α α' : Type*} {G : Fin m → Set α} {G' : Fin m → Set α'}
    (h : ∀ β, (G β).Nonempty ↔ (G' β).Nonempty) :
    nonemptyTuple c G = nonemptyTuple c G' := by
  classical
  funext β
  exact if_congr (h β) rfl rfl

/-- A sum of copies of an idempotent element and of zeros is the element itself as soon as one
copy occurs. -/
theorem sum_ite_of_add_self {c : M} (hc : c + c = c) {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (∑ i ∈ s, if P i then c else 0) = open Classical in if ∃ i ∈ s, P i then c else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    by_cases h1 : P a <;> by_cases h2 : ∃ i ∈ s, P i <;> simp [h1, h2, hc]

/-- For an idempotent element `c`, pushing forward the tuple that records which sets are not
empty along a map of pointed sets gives the tuple that records which unions over the fibres of
the map are not empty. -/
theorem gammaPush_nonemptyTuple {c : M} (hc : c + c = c) {α : Type*}
    (f : Fin (m + 1) → Fin (m' + 1)) (G : Fin m → Set α) :
    gammaPush f (nonemptyTuple c G) =
      nonemptyTuple c fun j => ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), G β := by
  classical
  funext j
  have h1 : ∀ i : Fin m, (if f i.succ = j.succ then nonemptyTuple c G i else 0) =
      if f i.succ = j.succ ∧ (G i).Nonempty then c else 0 := fun i => by
    by_cases h : f i.succ = j.succ <;> simp [nonemptyTuple, h]
  simp only [gammaPush, h1]
  rw [sum_ite_of_add_self hc]
  simp only [nonemptyTuple, Set.nonempty_iUnion, Finset.mem_univ, true_and, exists_prop]

end Tuple

/-- The preimage of a subset of the graph space with a point over every parameter, under the map
induced by a map of vertex sets, is not empty. -/
theorem GraphInf.nonempty_preimage_map {X F : Type} {E : X → Type} {d l l' : ℕ}
    (f : Fin (l' + 1) → Fin (l + 1))
    {G : Set (GraphInf F E d l)} (h : ∀ s : ExtSimplex l, ∃ z ∈ G, z.1.1.2.2 = s) :
    (GraphInf.map f ⁻¹' G).Nonempty := by
  obtain ⟨z, hz, hzs⟩ := h (ExtSimplex.map f (ExtSimplex.vertex 0))
  refine ⟨(((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex 0), z.1.2), z.2), ?_⟩
  have : GraphInf.map f (((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex 0), z.1.2), z.2) = z :=
    Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hzs.symm)) rfl) rfl
  exact this ▸ hz

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n m m' l l' : ℕ} {k k' : Fin 0 → ℕ} {M : Type} [AddCommMonoid M]

/-- The spatial structure maps of the closed structured manifolds keep the entries that are not
empty. -/
theorem StableStrTuple.nonemptyTuple_spatial (c : M) (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple F E n 0 m k l) :
    nonemptyTuple c (p.spatial f).1.2 = nonemptyTuple c p.1.2 :=
  nonemptyTuple_congr c fun β =>
    ⟨fun ⟨z, hz⟩ => ⟨GraphInf.map f z, hz⟩,
      fun h => GraphInf.nonempty_preimage_map f (p.exists_mem_of_nonempty β h)⟩

/-- With no box direction the simplicial structure maps keep every entry. -/
theorem StableStrTuple.nonemptyTuple_reindex (c : M)
    (g : ∀ i : Fin 0, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableStrTuple F E n 0 m k l) :
    nonemptyTuple c (p.reindex g).1.2 = nonemptyTuple c p.1.2 :=
  nonemptyTuple_congr c fun _ =>
    ⟨fun ⟨z, hz⟩ => ⟨z, hz.1⟩, fun ⟨z, hz⟩ => ⟨z, hz, fun i => i.elim0⟩⟩

/-- The spatial structure maps of the closed structured manifolds with coloured boundary keep
the entries that are not empty. -/
theorem StableBdryTuple.nonemptyTuple_spatial (c : M) (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableBdryTuple F E n 0 m k l) :
    nonemptyTuple c (p.spatial f).1.2 = nonemptyTuple c p.1.2 :=
  nonemptyTuple_congr c fun β =>
    ⟨fun ⟨z, hz⟩ => ⟨GraphInf.map f z, hz⟩,
      fun h => GraphInf.nonempty_preimage_map f (p.exists_mem_of_nonempty β h)⟩

/-- With no box direction the simplicial structure maps keep every entry. -/
theorem StableBdryTuple.nonemptyTuple_reindex (c : M)
    (g : ∀ i : Fin 0, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableBdryTuple F E n 0 m k l) :
    nonemptyTuple c (p.reindex g).1.2 = nonemptyTuple c p.1.2 :=
  nonemptyTuple_congr c fun _ =>
    ⟨fun ⟨z, hz⟩ => ⟨z, hz.1⟩, fun ⟨z, hz⟩ => ⟨z, hz, fun i => i.elim0⟩⟩

/-- Regarding closed structured manifolds as manifolds with empty coloured boundary keeps the
entries that are not empty. -/
theorem StableStrTuple.nonemptyTuple_toBdry (c : M) {d : ℕ} {k : Fin d → ℕ}
    (p : StableStrTuple F E n d m k l) :
    nonemptyTuple c p.toBdry.1.2 = nonemptyTuple c p.1.2 :=
  nonemptyTuple_congr c fun _ => Set.image_nonempty

variable (F E)

/-- The map of `Γ`-objects from the closed structured manifolds of dimension `n`, the structured
bordisms with no direction, to a commutative monoid `M` given by an idempotent element `c`: an
entry of a tuple goes to `c` when it is not empty and to `0` when it is empty. -/
noncomputable def PBordStrGamma.nonemptyTrans (n : ℕ) (c : M) (hc : c + c = c) :
    PBordStrGamma F E n 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StableStrTuple F E n 0 m (fun i => (K.unop i).len)
            L.unop.len => nonemptyTuple c p.1.2
          naturality := fun L L' f => by
            ext p
            exact StableStrTuple.nonemptyTuple_spatial c f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p
        exact StableStrTuple.nonemptyTuple_reindex c (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p
    exact (gammaPush_nonemptyTuple hc f.hom.toFun p.1.2).symm

/-- The map of `Γ`-objects from the closed structured manifolds of dimension `n` with coloured
boundary to a commutative monoid `M` given by an idempotent element `c`: an entry of a tuple
goes to `c` when it is not empty and to `0` when it is empty. -/
noncomputable def PBordStrBdryGamma.nonemptyTrans (n : ℕ) (c : M) (hc : c + c = c) :
    PBordStrBdryGamma F E n 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StableBdryTuple F E n 0 m (fun i => (K.unop i).len)
            L.unop.len => nonemptyTuple c p.1.2
          naturality := fun L L' f => by
            ext p
            exact StableBdryTuple.nonemptyTuple_spatial c f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p
        exact StableBdryTuple.nonemptyTuple_reindex c (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p
    exact (gammaPush_nonemptyTuple hc f.hom.toFun p.1.2).symm

/-- The map that records the entries that are not empty restricts, along the inclusion of the
closed structured manifolds among those with coloured boundary, to the map that records the
entries that are not empty. -/
theorem PBordStrBdryGamma.inclusion_comp_nonemptyTrans (n : ℕ) (c : M) (hc : c + c = c) :
    PBordStrBdryGamma.inclusion F E n 0 ≫ PBordStrBdryGamma.nonemptyTrans F E n c hc =
      PBordStrGamma.nonemptyTrans F E n c hc := by
  ext m K L p : 8
  exact StableStrTuple.nonemptyTuple_toBdry c p

variable {F E} in
/-- Shifting closed structured manifolds into the half-space by a positive amount keeps the
entries that are not empty. -/
theorem StableStrTuple.nonemptyTuple_toBdryAt_of_pos (c : M) {a : ℝ} (ha : 0 < a) {d : ℕ}
    {k : Fin d → ℕ} (p : StableStrTuple F E n d m k l) :
    nonemptyTuple c (p.toBdryAt a ha.ne').1.2 = nonemptyTuple c p.1.2 :=
  nonemptyTuple_congr c fun β => by
    rw [StableStrTuple.toBdryAt_of_pos ha p β]
    exact Set.image_nonempty

variable {F E} in
/-- Shifting closed structured manifolds by a negative amount, out of the half-space, leaves
only empty entries. -/
theorem StableStrTuple.nonemptyTuple_toBdryAt_of_neg (c : M) {a : ℝ} (ha : a < 0) {d : ℕ}
    {k : Fin d → ℕ} (p : StableStrTuple F E n d m k l) :
    nonemptyTuple c (p.toBdryAt a ha.ne).1.2 = fun _ => 0 := by
  funext β
  refine if_neg ?_
  rw [StableStrTuple.toBdryAt_of_neg ha p β]
  exact Set.not_nonempty_empty

/-- The map that records the entries that are not empty restricts to the map that records the
entries that are not empty along the inclusion of the closed structured manifolds by any
positive shift. -/
theorem PBordStrBdryGamma.inclusionAt_comp_nonemptyTrans_of_pos (n : ℕ) (c : M)
    (hc : c + c = c) {a : ℝ} (ha : 0 < a) :
    PBordStrBdryGamma.inclusionAt F E n 0 a ha.ne' ≫
        PBordStrBdryGamma.nonemptyTrans F E n c hc =
      PBordStrGamma.nonemptyTrans F E n c hc := by
  ext m K L p : 8
  exact StableStrTuple.nonemptyTuple_toBdryAt_of_pos c ha p

/-- Along the map that shifts the closed structured manifolds by a negative amount, out of the
half-space, the map that records the entries that are not empty restricts to the zero map. -/
theorem PBordStrBdryGamma.inclusionAt_comp_nonemptyTrans_of_neg (n : ℕ) (c : M)
    (hc : c + c = c) {a : ℝ} (ha : a < 0) :
    PBordStrBdryGamma.inclusionAt F E n 0 a ha.ne ≫
        PBordStrBdryGamma.nonemptyTrans F E n c hc =
      gammaMonoid.zeroTrans (PBordStrGamma F E n 0)
        ((Functor.const _).obj (AddCommMonCat.of M)) := by
  ext m K L p : 8
  exact StableStrTuple.nonemptyTuple_toBdryAt_of_neg c ha p

/-- The map that records the entries that are not empty by the element `0` is the zero map. -/
theorem PBordStrGamma.nonemptyTrans_zero (n : ℕ) :
    PBordStrGamma.nonemptyTrans F E n (0 : M) (add_zero 0) =
      gammaMonoid.zeroTrans (PBordStrGamma F E n 0)
        ((Functor.const _).obj (AddCommMonCat.of M)) := by
  ext m K L p : 8
  funext β
  exact ite_self 0

end HigherBord

namespace HigherCat

open NUpleSimplicialSpace

/-- The restriction along a map `ι` of `Γ`-objects of the functor of a natural transformation
`G` is the functor of the composite of `ι` and `G`. -/
theorem symmMonoidalFun.objMap_precomp_ofNatTrans {n : ℕ}
    {A A' B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (ι : A ⟶ A') (G : A' ⟶ B) :
    objMap (symmMonoidalFun.precomp ι B) (symmMonoidalFun.ofNatTrans G) =
      symmMonoidalFun.ofNatTrans (ι ≫ G) := by
  refine (coherentNat.precomp_ofNatTrans _ _).trans ?_
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- With no direction and values in a commutative monoid, two natural transformations whose
functors are equivalent symmetric monoidal functors agree on objects: the functors lie in one
path component of the space of functors, evaluation at an object carries it to one path
component of a discrete space. -/
theorem symmMonoidalFun.app_eq_of_isEquivalentObj_ofNatTrans {M : Type} [AddCommMonoid M]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
    {G G' : A ⟶ (gammaConst 0).obj (AddCommMonCat.of M)}
    (h : IsEquivalentObj (symmMonoidalFun A ((gammaConst 0).obj (AddCommMonCat.of M)))
      (symmMonoidalFun.ofNatTrans G) (symmMonoidalFun.ofNatTrans G'))
    (x : (A.obj (1 : ℕ)).Obj) :
    ((G.app (1 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌) x =
      ((G'.app (1 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌) x := by
  have h1 := congrArg (SSet.mapπ₀ (symmMonoidalFun.evalObj
    ((gammaConst 0).obj (AddCommMonCat.of M)) x))
    (show SSet.π₀.mk (X := (symmMonoidalFun A
      ((gammaConst 0).obj (AddCommMonCat.of M))).core) (symmMonoidalFun.ofNatTrans G) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans G') from h)
  have h2 := (SSet.mapπ₀_mk _ _).symm.trans (h1.trans (SSet.mapπ₀_mk _ _))
  have e : ∀ H : A ⟶ (gammaConst 0).obj (AddCommMonCat.of M),
      (symmMonoidalFun.evalObj ((gammaConst 0).obj (AddCommMonCat.of M)) x).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans H) =
        ((H.app (1 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌) x := fun H => by
    rw [symmMonoidalFun.evalObj_eq]
    exact coherentNat.evalAt_ofNatTrans _ _ _
  exact eq_of_isEquivalentObj_const_discrete (n := 0) (S := Fin 1 → M)
    ((congrArg SSet.π₀.mk (e G)).symm.trans (h2.trans (congrArg SSet.π₀.mk (e G'))))

end HigherCat
