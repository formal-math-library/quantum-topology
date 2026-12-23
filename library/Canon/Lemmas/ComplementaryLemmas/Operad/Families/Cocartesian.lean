import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.ComplementaryLemmas.Operad.Families.FinPointed
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.InfinityOperad

/-!
# CoCartesian maps of finite families

A map of finite families of objects of a category `J` consists of a map of finite pointed sets and
of a morphism of `J` for each member that is not sent to the base point. It is coCartesian over the
finite pointed sets if it exhibits each member of the target as a coproduct of the members that are
sent there. So the finite families form a symmetric monoidal ∞-category if `J` has finite
coproducts.

## Main results

* `ComplementaryLemmas.Families.isCocartesianOver_proj`: the criterion.
* `ComplementaryLemmas.Families.isCocartesianOver_of_isIso`, `ComplementaryLemmas.Families.isIso_of_inert`: a map
  over an inert map is coCartesian exactly if its components are isomorphisms.
* `ComplementaryLemmas.Families.isSymmetricMonoidalInfinityCategory`: the symmetric monoidal ∞-category.
-/

universe v u

open CategoryTheory Limits SSet

namespace ComplementaryLemmas.Families

variable {J : Type u} [Category.{v} J] {K L M : Amalg J}

/-- A composite of maps of families at a member that the first map keeps. -/
theorem comp_apply_of_eq_some (f : K ⟶ L) (g : L ⟶ M) {i : Fin K.len} {j : Fin L.len}
    {a : K.obj i ⟶ L.obj j} (h : f i = some ⟨j, a⟩) :
    (f ≫ g) i = (g j).map fun b => ⟨b.1, a ≫ b.2⟩ :=
  congrArg (fun x : Option (Σ j, K.obj i ⟶ L.obj j) =>
    x.bind fun a => (g a.1).map fun b => (⟨b.1, a.2 ≫ b.2⟩ : Σ k, K.obj i ⟶ M.obj k)) h

/-- A composite of maps of families at a member that the first map leaves out. -/
theorem comp_apply_of_eq_none (f : K ⟶ L) (g : L ⟶ M) {i : Fin K.len} (h : f i = none) :
    (f ≫ g) i = none :=
  congrArg (fun x : Option (Σ j, K.obj i ⟶ L.obj j) =>
    x.bind fun a => (g a.1).map fun b => (⟨b.1, a.2 ≫ b.2⟩ : Σ k, K.obj i ⟶ M.obj k)) h

/-- Two morphisms to a member are equal if they are equal among the morphisms to all members. -/
theorem eq_of_some_eq_some {n : ℕ} {H : Fin n → Type v} {j : Fin n} {a b : H j}
    (h : some (⟨j, a⟩ : Σ j, H j) = some ⟨j, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj (Option.some_injective _ h)).2

/-- A map of families is coCartesian if it exhibits each member of the target as a coproduct of the
members of the source that it sends there. -/
theorem isCocartesianOver_proj (f : K ⟶ L)
    (h : ∀ (j : Fin L.len) (Y : J)
      (g : ∀ (i : Fin K.len) (a : K.obj i ⟶ L.obj j), f i = some ⟨j, a⟩ → (K.obj i ⟶ Y)),
      ∃! t : L.obj j ⟶ Y, ∀ i a hi, a ≫ t = g i a hi) :
    OperatorNerve.IsCocartesianOver (Amalg.proj J) f := by
  intro M g w hw
  have hw' (i : Fin K.len) : w.hom.toFun ((f i).map Sigma.fst) = (g i).map Sigma.fst :=
    congrArg (fun m : (Amalg.proj J).obj K ⟶ (Amalg.proj J).obj M => m.hom.toFun (some i)) hw
  have key (j : Fin L.len) : ∃! x : Option (Σ k, L.obj j ⟶ M.obj k),
      x.map Sigma.fst = w.hom.toFun (some j) ∧
        ∀ i a, f i = some ⟨j, a⟩ → x.map (fun b => ⟨b.1, a ≫ b.2⟩) = g i := by
    cases hk : w.hom.toFun (some j) with
    | none =>
      refine ⟨none, ⟨rfl, fun i a hi => ?_⟩, fun y hy => Option.map_eq_none_iff.1 hy.1⟩
      have h1 := hw' i
      rw [hi] at h1
      exact (Option.map_eq_none_iff.1 (h1.symm.trans hk)).symm
    | some k =>
      have hb (i) (a : K.obj i ⟶ L.obj j) (hi : f i = some ⟨j, a⟩) :
          ∃ b : K.obj i ⟶ M.obj k, g i = some ⟨k, b⟩ := by
        have h1 := hw' i
        rw [hi] at h1
        obtain ⟨⟨k', b⟩, hb, hb'⟩ := Option.map_eq_some_iff.1 (h1.symm.trans hk)
        obtain rfl : k' = k := hb'
        exact ⟨b, hb⟩
      choose b hb using hb
      obtain ⟨t, ht, hu⟩ := h j (M.obj k) b
      refine ⟨some ⟨k, t⟩, ⟨rfl, fun i a hi => ?_⟩, ?_⟩
      · rw [hb i a hi, ← ht i a hi]
        rfl
      · rintro (_ | ⟨k', t'⟩) ⟨hy, hy'⟩
        · cases hy
        obtain rfl : k' = k := Option.some_injective _ hy
        refine congrArg (fun t => some (⟨k', t⟩ : Σ k, L.obj j ⟶ M.obj k)) (hu t' fun i a hi => ?_)
        exact eq_of_some_eq_some ((hy' i a hi).trans (hb i a hi))
  choose x hx hx' using key
  have hp (y : L ⟶ M) (hy : (Amalg.proj J).map y = w) (j : Fin L.len) :
      (y j).map Sigma.fst = w.hom.toFun (some j) := congrArg (fun m => m.hom.toFun (some j)) hy
  refine ⟨x, ⟨?_, ?_⟩, fun y hy => funext fun j => hx' j (y j) ⟨hp y hy.1 j, fun i a hi => ?_⟩⟩
  · exact pointedHom_ext fun j => (hx j).1
  · refine funext fun i => ?_
    cases hi : f i with
    | none =>
      have h1 : (g i).map Sigma.fst = none := by
        rw [← hw' i, hi]
        exact w.hom.map_point
      exact (comp_apply_of_eq_none f _ hi).trans (Option.map_eq_none_iff.1 h1).symm
    | some a => exact (comp_apply_of_eq_some f _ hi).trans ((hx a.1).2 i a.2 hi)
  · rw [← hy.2]
    exact (comp_apply_of_eq_some f y hi).symm

/-- A map of families over an inert map is coCartesian if its components are isomorphisms. -/
theorem isCocartesianOver_of_isIso (f : K ⟶ L) (hf : FinPointed.inert ((Amalg.proj J).map f))
    (h : ∀ i a, f i = some a → IsIso a.2) : OperatorNerve.IsCocartesianOver (Amalg.proj J) f := by
  refine isCocartesianOver_proj f fun j Y g => ?_
  obtain ⟨_ | i, hi, hu⟩ := hf j
  · cases hi
  obtain ⟨⟨j', a⟩, ha, hj⟩ := Option.map_eq_some_iff.1 (show (f i).map Sigma.fst = some j from hi)
  obtain rfl : j' = j := hj
  have : IsIso a := h i _ ha
  refine ⟨inv a ≫ g i a ha, fun i' a' ha' => ?_, fun t ht => ?_⟩
  · obtain rfl : i' = i :=
      Option.some_injective _ (hu (some i') (congrArg (Option.map Sigma.fst) ha'))
    obtain rfl : a' = a := eq_of_some_eq_some (ha'.symm.trans ha)
    exact IsIso.hom_inv_id_assoc _ _
  · exact (IsIso.eq_inv_comp a).2 (ht i a ha)

/-- A map from the empty family is coCartesian if the members of its target are initial. -/
theorem isCocartesianOver_of_len_eq_zero (f : K ⟶ L) (hK : K.len = 0)
    (h : ∀ j, Nonempty (IsInitial (L.obj j))) :
    OperatorNerve.IsCocartesianOver (Amalg.proj J) f :=
  have : IsEmpty (Fin K.len) := hK ▸ inferInstance
  isCocartesianOver_proj f fun j Y _ => ⟨(h j).some.to Y, fun i => isEmptyElim i,
    fun _ _ => (h j).some.hom_ext _ _⟩

section Coproducts

variable [HasFiniteCoproducts J] {b : FinPointed}

/-- The coproducts of the members of a family over the fibres of a map. -/
noncomputable abbrev fibreFamily (K : Amalg J) (α : FinPointed.of K.len ⟶ b) : Amalg J :=
  ⟨b, fun j => ∐ fun i : {i : Fin K.len // α.hom.toFun (some i) = some j} => K.obj i⟩

/-- The map from a family to the coproducts over the fibres. -/
noncomputable def toFibreFamily (K : Amalg J) (α : FinPointed.of K.len ⟶ b) :
    K ⟶ fibreFamily K α := fun i =>
  (α.hom.toFun (some i)).attach.map fun j => ⟨j.1,
    Sigma.ι (fun i : {i : Fin K.len // α.hom.toFun (some i) = some j.1} => K.obj i) ⟨i, j.2⟩⟩

/-- The component of the map at a member that is kept. -/
theorem toFibreFamily_apply (α : FinPointed.of K.len ⟶ b) {i : Fin K.len} {j : Fin b}
    (h : α.hom.toFun (some i) = some j) : toFibreFamily K α i = some ⟨j,
      Sigma.ι (fun i : {i : Fin K.len // α.hom.toFun (some i) = some j} => K.obj i) ⟨i, h⟩⟩ := by
  have h' : (α.hom.toFun (some i)).attach = some ⟨j, h⟩ := Option.attach_eq_some_iff.2 h
  unfold toFibreFamily
  rw [h']
  rfl

/-- The map lies over the given one. -/
theorem proj_map_toFibreFamily (α : FinPointed.of K.len ⟶ b) :
    (Amalg.proj J).map (toFibreFamily K α) = α := by
  refine pointedHom_ext fun i => ?_
  change ((α.hom.toFun (some i)).attach.map _).map Sigma.fst = _
  rw [Option.map_map]
  exact Option.attach_map_subtype_val _

/-- The map is coCartesian. -/
theorem isCocartesianOver_toFibreFamily (α : FinPointed.of K.len ⟶ b) :
    OperatorNerve.IsCocartesianOver (Amalg.proj J) (toFibreFamily K α) := by
  refine isCocartesianOver_proj _ fun j Y g => ⟨Sigma.desc fun i =>
    g i.1 _ (toFibreFamily_apply α i.2), fun i a hi => ?_,
      fun t ht => Sigma.hom_ext _ _ fun i => ?_⟩
  · have h : α.hom.toFun (some i) = some j := by
      rw [← proj_map_toFibreFamily (K := K) α]
      exact congrArg (Option.map Sigma.fst) hi
    obtain rfl := eq_of_some_eq_some ((toFibreFamily_apply α h).symm.trans hi)
    exact Sigma.ι_desc _ _
  · rw [Sigma.ι_desc]
    exact ht i.1 _ _

end Coproducts

/-- The map from a family to the family of its `i`-th member. -/
def component (K : Amalg J) (i : Fin K.len) : K ⟶ (⟨1, fun _ => K.obj i⟩ : Amalg J) := fun k =>
  if h : k = i then some ⟨0, eqToHom (congrArg K.obj h)⟩ else none

/-- The map to the `i`-th member at this member. -/
theorem component_self (i : Fin K.len) : component K i i = some ⟨0, 𝟙 _⟩ :=
  dif_pos rfl

/-- The map to the `i`-th member at another member. -/
theorem component_of_ne {i k : Fin K.len} (h : k ≠ i) : component K i k = none :=
  dif_neg h

/-- The map to the `i`-th member lies over the map that keeps one element. -/
theorem proj_map_component (i : Fin K.len) :
    (Amalg.proj J).map (component K i) = FinPointed.proj K.len i := by
  refine congrArg FinPointed.ofPartial (funext fun k => ?_)
  by_cases h : k = i
  · subst h
    rw [component_self, if_pos rfl]
    rfl
  · rw [component_of_ne h, if_neg h]
    rfl

/-- The map to the `i`-th member is coCartesian. -/
theorem isCocartesianOver_component (i : Fin K.len) :
    OperatorNerve.IsCocartesianOver (Amalg.proj J) (component K i) := by
  refine isCocartesianOver_of_isIso _ (fun j => ⟨some i, ?_, ?_⟩) fun k a ha => ?_
  · exact (congrArg (Option.map Sigma.fst) (component_self i)).trans
      (congrArg some (Subsingleton.elim _ _))
  · rintro (_ | k) hk
    · cases hk
    by_contra h
    cases (congrArg (Option.map Sigma.fst)
      (component_of_ne fun h' => h (congrArg some h'))).symm.trans hk
  · by_cases h : k = i
    · subst h
      obtain rfl := Option.some_injective _ ((component_self k).symm.trans ha)
      exact inferInstanceAs (IsIso (𝟙 _))
    · cases (component_of_ne h).symm.trans ha

/-- The map of families with one member given by a morphism. -/
def single {X Y : J} (a : X ⟶ Y) : (⟨1, fun _ => X⟩ : Amalg J) ⟶ ⟨1, fun _ => Y⟩ := fun _ =>
  some ⟨0, a⟩

/-- The components of a coCartesian map of families over an inert map are isomorphisms. -/
theorem isIso_of_inert {f : K ⟶ L} (hf : FinPointed.inert ((Amalg.proj J).map f))
    (h : OperatorNerve.IsCocartesianOver (Amalg.proj J) f) {i : Fin K.len} {j : Fin L.len}
    {a : K.obj i ⟶ L.obj j} (ha : f i = some ⟨j, a⟩) : IsIso a := by
  have h1 : f ≫ component L j = component K i ≫ single a := funext fun k => by
    by_cases hk : k = i
    · subst hk
      rw [comp_apply_of_eq_some _ _ ha, component_self,
        comp_apply_of_eq_some _ _ (component_self k)]
      exact congrArg (fun c => some (⟨0, c⟩ : Σ _ : Fin 1, K.obj k ⟶ L.obj j))
        ((Category.comp_id a).trans (Category.id_comp a).symm)
    · rw [comp_apply_of_eq_none _ _ (component_of_ne hk)]
      cases hb : f k with
      | none => exact comp_apply_of_eq_none _ _ hb
      | some b =>
        rw [comp_apply_of_eq_some _ _ hb, component_of_ne fun h' => hk (Option.some_injective _
          ((hf j).unique ((congrArg (Option.map Sigma.fst) hb).trans (congrArg some h'))
            (congrArg (Option.map Sigma.fst) ha)))]
        rfl
  have h2 : (Amalg.proj J).map (single a) = 𝟙 (FinPointed.of 1) := pointedHom_ext fun k =>
    congrArg some (Subsingleton.elim (α := Fin 1) 0 k)
  have h3 := congrArg (Amalg.proj J).map h1
  rw [Functor.map_comp, Functor.map_comp, h2, proj_map_component] at h3
  obtain ⟨t, ⟨ht, ht'⟩, -⟩ := h (component K i) (FinPointed.proj L.len j)
    (h3.trans (Category.comp_id _))
  have h4 : t ≫ single a = component L j :=
    (h (f ≫ component L j) ((Amalg.proj J).map (component L j))
      ((Amalg.proj J).map_comp _ _).symm).unique ⟨by
        rw [Functor.map_comp, ht, h2, proj_map_component]
        exact Category.comp_id _, by rw [← Category.assoc, ht', h1]⟩ ⟨rfl, rfl⟩
  obtain ⟨⟨k, s⟩, hs, -⟩ := Option.map_eq_some_iff.1
    (show (t j).map Sigma.fst = some 0 from
      (congrArg (fun m => m.hom.toFun (some j)) ht).trans (if_pos rfl))
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have h5 := congrFun ht' i
  rw [comp_apply_of_eq_some _ _ ha, hs, component_self] at h5
  have h6 := congrFun h4 j
  rw [comp_apply_of_eq_some _ _ hs, component_self] at h6
  exact ⟨s, eq_of_some_eq_some h5, eq_of_some_eq_some h6⟩

/-- A family is the relative product of its members. -/
theorem isProductOver_component (K : Amalg J) :
    OperatorNerve.IsProductOver (Amalg.proj J) (component K) := by
  intro M α g hg
  have key (a : Fin M.len) : ∃! x : Option (Σ k, M.obj a ⟶ K.obj k),
      x.map Sigma.fst = α.hom.toFun (some a) ∧ ∀ i,
        (x.bind fun b => (component K i b.1).map fun c => (⟨c.1, b.2 ≫ c.2⟩ :
          Σ _ : Fin 1, M.obj a ⟶ K.obj i)) = g i a := by
    obtain ⟨o, ho⟩ : ∃ o : Option (Fin K.len), α.hom.toFun (some a) = o := ⟨_, rfl⟩
    have h1 (i : Fin K.len) :
        (o.bind fun k => (component K i k).map Sigma.fst) = (g i a).map Sigma.fst := by
      subst ho
      exact congrArg (fun m => m.hom.toFun (some a)) (hg i)
    rw [ho]
    obtain _ | k := o
    · exact ⟨none, ⟨rfl, fun i => (Option.map_eq_none_iff.1 (h1 i).symm).symm⟩,
        fun y hy => Option.map_eq_none_iff.1 hy.1⟩
    have h2 := h1 k
    rw [Option.bind_some, component_self] at h2
    obtain ⟨⟨j, b⟩, hb, -⟩ := Option.map_eq_some_iff.1 h2.symm
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨some ⟨k, b⟩, ⟨rfl, fun i => ?_⟩, ?_⟩
    · rw [Option.bind_some]
      by_cases h : k = i
      · subst h
        rw [component_self, hb]
        exact congrArg (fun c => some (⟨0, c⟩ : Σ _ : Fin 1, M.obj a ⟶ K.obj k))
          (Category.comp_id b)
      · have h3 := h1 i
        rw [Option.bind_some, component_of_ne h] at h3
        rw [component_of_ne h]
        exact (Option.map_eq_none_iff.1 h3.symm).symm
    · rintro (_ | ⟨k', c⟩) ⟨hy, hy'⟩
      · cases hy
      obtain rfl : k' = k := Option.some_injective _ hy
      have h3 := hy' k'
      rw [Option.bind_some, component_self, hb] at h3
      refine congrArg (fun t => some (⟨k', t⟩ : Σ k, M.obj a ⟶ K.obj k)) ?_
      exact (Category.comp_id c).symm.trans (eq_of_some_eq_some h3)
  choose x hx hx' using key
  exact ⟨x, ⟨pointedHom_ext fun a => (hx a).1, fun i => funext fun a => (hx a).2 i⟩,
    fun y hy => funext fun a => hx' a (y a) ⟨congrArg (fun m => m.hom.toFun (some a)) hy.1,
      fun i => congrFun (hy.2 i) a⟩⟩

/-- A family with one member is given by an object. -/
theorem exists_eq_single (h : (Amalg.proj J).obj K = FinPointed.of 1) :
    ∃ Y : J, K = ⟨1, fun _ => Y⟩ := by
  obtain ⟨n, Y⟩ := K
  obtain rfl : n = 1 := h
  exact ⟨Y 0, congrArg (Amalg.mk 1) (funext fun j => congrArg Y (Subsingleton.elim j 0))⟩

/-- **The finite families of objects of a category with finite coproducts form a symmetric monoidal
∞-category**: the tensor product is the coproduct. -/
theorem isSymmetricMonoidalInfinityCategory [HasFiniteCoproducts J] :
    IsSymmetricMonoidalInfinityCategory (OperatorNerve.projection (Amalg.proj J)) := by
  have lift (K : Amalg J) {b : FinPointed} (α : (Amalg.proj J).obj K ⟶ b) :
      ∃ (L : Amalg J) (hL : (Amalg.proj J).obj L = b) (f : K ⟶ L),
        (Amalg.proj J).map f = α ≫ eqToHom hL.symm ∧
          OperatorNerve.IsCocartesianOver (Amalg.proj J) f :=
    ⟨fibreFamily K α, rfl, toFibreFamily K α,
      (proj_map_toFibreFamily α).trans (Category.comp_id _).symm, isCocartesianOver_toFibreFamily α⟩
  refine ⟨OperatorNerve.isCocartesianFibration_projection _ lift,
    OperatorNerve.isInfinityOperad_projection (fun K _ α _ => lift K α)
      (fun K => ⟨fun i => ⟨1, fun _ => K.obj i⟩, fun _ => rfl, component K,
        isProductOver_component K, fun i => ⟨isCocartesianOver_component i,
          (proj_map_component i).trans (Category.comp_id _).symm⟩⟩) fun n y hy => ?_⟩
  choose Y hY using fun i => exists_eq_single (hy i)
  obtain rfl : y = fun i => ⟨1, fun _ => Y i⟩ := funext hY
  exact ⟨⟨n, Y⟩, rfl, component ⟨n, Y⟩, fun i => ⟨isCocartesianOver_component (K := ⟨n, Y⟩) i,
    (proj_map_component (K := ⟨n, Y⟩) i).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

end ComplementaryLemmas.Families
