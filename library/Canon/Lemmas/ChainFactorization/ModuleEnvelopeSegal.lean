import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The Segal condition for the envelope of left modules

The fibre of the envelope of the left module operad over `⟨n⟩` is the nerve of the category of
families with `n` members, pushforward along a pointed map gives the functor associated to its
edge, and taking the members is an equivalence from the families with `n` members to the
`n`-tuples of families with one member.

## Main definitions and results

* `ChainFactorization.ModuleFamily.Members n`, with
  `ChainFactorization.ModuleFamily.Members.fibreIso`: the fibre over `⟨n⟩`.
* `ChainFactorization.ModuleFamily.Members.isAssociatedFunctor_pushMap`: pushforward is
  associated to its edge.
* `ChainFactorization.ModuleFamily.Members.isEquivalence_membersFunctor`: a family is the tuple
  of its members.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat Limits

noncomputable section

namespace ChainFactorization

namespace ModuleFamily

/-- A family with `n` members. -/
structure Members (n : ℕ) : Type u where
  /-- The points of all the members. -/
  points : leftModuleOperad.Pair
  /-- The member to which a point belongs. -/
  index : Fin points.1 → Fin n

namespace Members

/-- The underlying family. -/
abbrev family {n : ℕ} (x : Members.{u} n) : ModuleFamily.{u} :=
  ⟨n, x.points, x.index⟩

/-- The morphisms of families with `n` members: those that keep the members. -/
instance category (n : ℕ) : Category.{0} (Members.{u} n) where
  Hom x y := {f : x.family ⟶ y.family // f.1.2 = some}
  id x := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, funext fun a => by
    change (f.1.1.2 a).bind g.1.1.2 = some a
    rw [f.2, g.2]
    rfl⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- A morphism of the underlying families that keeps the members. -/
abbrev mkHom {n : ℕ} {x y : Members.{u} n} (f : x.family ⟶ y.family) (h : f.1.2 = some) : x ⟶ y :=
  ⟨f, h⟩

/-- The inclusion of the families with `n` members. -/
def incl (n : ℕ) : Members.{u} n ⥤ ModuleFamily.{u} where
  obj x := x.family
  map f := f.1

/-- The inclusion is injective on objects. -/
theorem incl_obj_injective (n : ℕ) : Function.Injective (incl.{u} n).obj := by
  rintro ⟨P, a⟩ ⟨Q, b⟩ h
  obtain ⟨-, h₁, h₂⟩ := ModuleFamily.mk.inj h
  subst h₁
  exact congrArg _ (eq_of_heq h₂)

/-- The inclusion is faithful. -/
instance incl_faithful (n : ℕ) : (incl.{u} n).Faithful where
  map_injective h := Subtype.ext h

/-- The families with `n` members lie over `⟨n⟩`. -/
theorem incl_comp_indexFunctor (n : ℕ) :
    incl.{u} n ⋙ indexFunctor = (Functor.const _).obj (FinPtd.of n) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    simp only [Functor.const_obj_map]
    exact f.2.trans rfl

/-- The families with `n` members land in the fibre over `⟨n⟩`. -/
theorem range_nerveMap_incl_le (n : ℕ) :
    Subcomplex.range (nerveMap (incl.{u} n)) ≤ fibre moduleEnvelope (NFin.pt n) :=
  range_le_fibre moduleEnvelope _ _ ((congrArg nerveMap (incl_comp_indexFunctor n)).trans
    (nerveMap_const (J := Members.{u} n) (FinPtd.of.{u} n)))

/-- A vertex of the fibre over `⟨n⟩` is a family with `n` members. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve ModuleFamily.{u}) _⦋0⦌)
    (hx : x ∈ (fibre moduleEnvelope (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ y : Members.{u} n, x = ComposableArrows.mk₀ ((incl n).obj y) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨⟨m, P, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : n = m := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => (s.obj 0).down) hφ
  exact ⟨⟨P, a⟩, rfl⟩

/-- An edge of the fibre over `⟨n⟩` is a morphism of families with `n` members. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve ModuleFamily.{u}) _⦋1⦌)
    (he : e ∈ (fibre moduleEnvelope (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (x y : Members.{u} n) (φ : x ⟶ y), e = ComposableArrows.mk₁ ((incl n).map φ) := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h1 : (NFin.{u}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} n)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1
    (h1.symm.trans (hψ.trans (nerveMap_app_mk₁ (F := indexFunctor) f)))
  obtain ⟨n₁, P, a⟩ := X
  obtain ⟨n₂, Q, b⟩ := Y
  obtain rfl : n = n₁ := congrArg ULift.down h₁
  obtain rfl : n = n₂ := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  exact ⟨⟨P, a⟩, ⟨Q, b⟩, ⟨f, (hf.trans ((congrArg₂ (fun s t => s ≫ indexFunctor.map f ≫ t) e1
    e2).trans ((Category.id_comp _).trans (Category.comp_id _)))).symm⟩, rfl⟩

/-- The nerve of the families with `n` members is the fibre over `⟨n⟩`. -/
def fibreIso (n : ℕ) :
    nerve (Members.{u} n) ≅ (fibre moduleEnvelope (NFin.pt n) : SSet.{u}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (incl.{u} n)) (range_nerveMap_incl_le n)) :=
    isIso_lift_nerveMap (incl.{u} n) (incl_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨x, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ x, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨x, x', φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (incl.{u} n)) (range_nerveMap_incl_le n))

/-- The isomorphism onto the fibre followed by the inclusion is the nerve of the inclusion. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso n).hom ≫ (fibre moduleEnvelope.{u} (NFin.pt n)).ι = nerveMap (incl n) :=
  rfl

variable {m k : ℕ}

/-- The pushforward of a family with `m` members along a pointed map. -/
abbrev push (α : Fin m → Option (Fin k)) (x : Members.{u} m) : Members.{u} k :=
  ⟨(pushforward x.family α).points, (pushforward x.family α).index⟩

/-- The morphism to the pushforward. -/
def toPush (α : Fin m → Option (Fin k)) (x : Members.{u} m) : x.family ⟶ (push α x).family :=
  toPushforward x.family α

/-- The morphism to the pushforward is coCartesian. -/
theorem isCoCartesianEdge_toPush (α : Fin m → Option (Fin k)) (x : Members.{u} m) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (toPush α x)) :=
  isCoCartesianEdge_toPushforward x.family α

/-- Two coCartesian morphisms out of a family over the same map of the indices have isomorphic
targets over the identity. -/
theorem nonempty_iso_of_isCoCartesianEdge {X : ModuleFamily.{u}} {x y : Members.{u} k}
    (f : X ⟶ x.family) (g : X ⟶ y.family) (h : indexFunctor.map f = indexFunctor.map g)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f))
    (hg : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ g)) : Nonempty (x ≅ y) := by
  have key := fun {a : Members.{u} k} (p : X ⟶ a.family)
      (hp : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ p)) (b : Members.{u} k)
      (q : X ⟶ b.family) (hpq : indexFunctor.map p = indexFunctor.map q) =>
    (isCoCartesianEdge_nerveMap_mk₁_iff indexFunctor p).1 hp q (𝟙 _)
      ((Category.comp_id _).trans hpq)
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := key f hf y g h
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := key g hg x f h.symm
  refine ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · refine (key f hf x f rfl).unique ⟨?_, ?_⟩ ⟨indexFunctor.map_id _, Category.comp_id _⟩
    · exact (mkHom u hu ≫ mkHom v hv).2
    · change f ≫ u ≫ v = f
      rw [← Category.assoc, hu', hv']
  · refine (key g hg y g rfl).unique ⟨?_, ?_⟩ ⟨indexFunctor.map_id _, Category.comp_id _⟩
    · exact (mkHom v hv ≫ mkHom u hu).2
    · change g ≫ v ≫ u = g
      rw [← Category.assoc, hv', hu']

/-- The morphism of pushforwards induced by a morphism over the identity exists and is unique. -/
theorem existsUnique_pushMap (α : Fin m → Option (Fin k)) {x y : Members.{u} m} (f : x ⟶ y) :
    ∃! h : (push α x).family ⟶ (push α y).family,
      h.1.2 = some ∧ toPush α x ≫ h = f.1 ≫ toPush α y := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff indexFunctor _).1 (isCoCartesianEdge_toPush α x)
    (f.1 ≫ toPush α y) (𝟙 _) (funext fun (a : Fin m) => ?_)
  change (α a).bind some = (f.1.1.2 a).bind α
  rw [f.2]
  exact Option.bind_fun_some (α a)

/-- Pushforward along a pointed map as a functor between families with given numbers of
members. -/
def pushFunctor (α : Fin m → Option (Fin k)) : Members.{u} m ⥤ Members.{u} k where
  obj x := push α x
  map f := mkHom (existsUnique_pushMap α f).choose (existsUnique_pushMap α f).choose_spec.1.1
  map_id x := Subtype.ext ((existsUnique_pushMap α (𝟙 x)).choose_spec.2 _
    ⟨indexFunctor.map_id _, (Category.comp_id _).trans (Category.id_comp _).symm⟩).symm
  map_comp {x y z} f g := Subtype.ext ((existsUnique_pushMap α (f ≫ g)).choose_spec.2 _
    ⟨(mkHom _ (existsUnique_pushMap α f).choose_spec.1.1 ≫
        mkHom _ (existsUnique_pushMap α g).choose_spec.1.1).2,
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (existsUnique_pushMap α g).choose)
          (existsUnique_pushMap α f).choose_spec.1.2)).trans
        ((Category.assoc _ _ _).trans ((congrArg (f.1 ≫ ·)
          (existsUnique_pushMap α g).choose_spec.1.2).trans (Category.assoc _ _ _).symm))⟩).symm

/-- The morphisms to the pushforwards form a natural transformation. -/
def pushTransformation (α : Fin m → Option (Fin k)) :
    incl.{u} m ⟶ pushFunctor α ⋙ incl k where
  app x := toPush α x
  naturality _ _ f := (existsUnique_pushMap α f).choose_spec.1.2.symm

/-- The natural transformation to the pushforwards along `α` lies over `α`. -/
theorem transformationFunctor_pushTransformation_comp (α : Fin m → Option (Fin k)) :
    transformationFunctor (pushTransformation.{u} α) ⋙ indexFunctor =
      CategoryTheory.Prod.fst (Fin 2) (Members.{u} m) ⋙
        ComposableArrows.mk₁ (show FinPtd.of.{u} m ⟶ FinPtd.of k from α) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    fin_cases i <;> rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq g.2
    · refine heq_of_eq (funext fun a => ?_)
      change (α a).bind ((pushFunctor α).map g).1.1.2 = α a
      rw [((pushFunctor α).map g).2]
      exact Option.bind_fun_some (α a)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq ((pushFunctor α).map g).2

/-- The map between fibres given by pushforward. -/
def pushMap (α : Fin m → Option (Fin k)) :
    (fibre moduleEnvelope (NFin.pt m) : SSet.{u}) ⟶ fibre moduleEnvelope (NFin.pt k) :=
  (fibreIso m).inv ≫ nerveMap (pushFunctor α) ≫ (fibreIso k).hom

/-- Pushforward along `α` is a functor associated to the edge of `α`. -/
theorem isAssociatedFunctor_pushMap (α : FinPtd.of.{u} m ⟶ FinPtd.of k) :
    IsAssociatedFunctor moduleEnvelope (nerve.edgeMk α) (pushMap α) :=
  isAssociatedFunctor_of_transformation indexFunctor α (pushFunctor α) (pushTransformation α)
    (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp α)
    (fun x => isCoCartesianEdge_toPush α x)

/-! ### A family is the tuple of its members -/

/-- The functor taking the members of a family. -/
def membersFunctor (n : ℕ) : Members.{u} n ⥤ ∀ _ : Fin n, Members.{u} 1 :=
  Functor.pi' fun i => pushFunctor (FinPtd.rho.{u} n i)

variable {n : ℕ}

/-- The point of the family under a point of its member. -/
def back (y : Members.{u} n) (i : Fin n)
    (t : Fin (push (FinPtd.rho.{u} n i) y).points.1) : Fin y.points.1 :=
  ((Fintype.equivFin (Kept y.family (FinPtd.rho.{u} n i))).symm t).1

/-- The point of its member given by a point of the family. -/
def front (y : Members.{u} n) (l : Fin y.points.1) :
    Fin (push (FinPtd.rho.{u} n (y.index l)) y).points.1 :=
  Fintype.equivFin (Kept y.family (FinPtd.rho.{u} n (y.index l))) ⟨l, by simp [FinPtd.rho]⟩

/-- The point under the point given by `l` is `l`. -/
theorem back_front (y : Members.{u} n) (l : Fin y.points.1) :
    back y (y.index l) (front y l) = l :=
  congrArg Subtype.val (Equiv.symm_apply_apply _ _)

/-- A point under a point of the member `i` belongs to it. -/
theorem index_back (y : Members.{u} n) (i : Fin n)
    (t : Fin (push (FinPtd.rho.{u} n i) y).points.1) :
    y.index (back y i t) = i := by
  have h : (if y.index (back y i t) = i then some (0 : Fin 1) else none).isSome = true :=
    ((Fintype.equivFin (Kept y.family (FinPtd.rho.{u} n i))).symm t).2
  by_contra hne
  rw [if_neg hne] at h
  exact absurd h (by decide)

/-- A point of a member is determined by the point under it. -/
theorem front_back (y : Members.{u} n) (i : Fin n)
    (t : Fin (push (FinPtd.rho.{u} n i) y).points.1) :
    (⟨y.index (back y i t), front y (back y i t)⟩ :
      Σ j, Fin (push (FinPtd.rho.{u} n j) y).points.1) = ⟨i, t⟩ := by
  have h : ∀ (j : Fin n) (s : Fin (push (FinPtd.rho.{u} n j) y).points.1),
      back y j s = back y i t →
        (⟨j, s⟩ : Σ j, Fin (push (FinPtd.rho.{u} n j) y).points.1) = ⟨i, t⟩ := by
    intro j s e
    obtain rfl : j = i := (index_back y j s).symm.trans ((congrArg y.index e).trans
      (index_back y i t))
    obtain rfl : s = t := (Equiv.injective _) (Subtype.ext e)
    rfl
  exact h _ _ (back_front y _)

/-- A point goes to the point `t` of a member exactly when it is the point under `t`. -/
theorem toPushforward_map_eq_some (y : Members.{u} n) (i : Fin n) (l : Fin y.points.1)
    (t : Fin (push (FinPtd.rho.{u} n i) y).points.1) :
    (toPush (FinPtd.rho.{u} n i) y).1.1.map l = some t ↔ l = back y i t :=
  ((toPush (FinPtd.rho.{u} n i) y).1.1.mem_fibre l t).symm.trans
    List.mem_singleton

/-- Two morphisms over the identity with the same composites to every member are equal. -/
theorem hom_ext_members {x y : Members.{u} n} {f g : x ⟶ y}
    (h : ∀ i, f.1 ≫ toPush (FinPtd.rho.{u} n i) y =
      g.1 ≫ toPush (FinPtd.rho.{u} n i) y) : f = g := by
  refine Subtype.ext (hom_ext (funext fun a => ?_) (funext fun l => ?_) (f.2.trans g.2.symm))
  · have key : ∀ {f g : x.family ⟶ y.family}, (∀ i, f ≫ toPush
        (FinPtd.rho.{u} n i) y = g ≫ toPush (FinPtd.rho.{u} n i) y) →
          ∀ l, f.1.1.map a = some l → g.1.1.map a = some l := by
      intro f g h l hl
      have h' : (f.1.1.map a).bind (toPush (FinPtd.rho.{u} n (y.index l)) y).1.1.map =
          (g.1.1.map a).bind (toPush (FinPtd.rho.{u} n (y.index l)) y).1.1.map :=
        congrArg (fun p => p.1.1.map a) (h (y.index l))
      rw [hl, Option.bind_some,
        (toPushforward_map_eq_some y _ l (front y l)).2 (back_front y l).symm] at h'
      obtain ⟨l', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h'.symm
      rwa [(toPushforward_map_eq_some y _ l' _).1 h₂, back_front] at h₁
    exact Option.ext fun l => ⟨key h l, key (fun i => (h i).symm) l⟩
  · have h' : ([back y (y.index l) (front y l)] : List (Fin y.points.1)).flatMap f.1.1.1.fibre =
        [back y (y.index l) (front y l)].flatMap g.1.1.1.fibre :=
      congrArg (fun p => p.1.1.fibre (front y l)) (h (y.index l))
    simpa [back_front] using h'

/-- Morphisms to every member come from one morphism over the identity. -/
theorem exists_hom_members {x y : Members.{u} n}
    (g : ∀ i, x.family ⟶ (push (FinPtd.rho.{u} n i) y).family)
    (hg : ∀ i, (g i).1.2 = FinPtd.rho.{u} n i) :
    ∃ f : x ⟶ y, ∀ i, f.1 ≫ toPush (FinPtd.rho.{u} n i) y = g i := by
  have hidx : ∀ {i a t}, (g i).1.1.map a = some t → x.index a = i := fun {i a t} h => by
    have h' := (g i).2 a
    rw [hg, h] at h'
    by_contra hne
    exact absurd ((if_neg hne).symm.trans h').symm (Option.some_ne_none _)
  have hmap : ∀ {a l}, ((g (x.index a)).1.1.map a).map (back y (x.index a)) = some l ↔
      (g (y.index l)).1.1.map a = some (front y l) := fun {a l} => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (congrArg (fun z : Σ j, Fin (push (FinPtd.rho.{u} n j) y).points.1 =>
        (g z.1).1.1.map a = some z.2) (front_back y _ t)).mpr ht
    · have h' : ∀ i t, (g i).1.1.map a = some t →
          ((g (x.index a)).1.1.map a).map (back y (x.index a)) = some (back y i t) := by
        intro i t ht
        obtain rfl := hidx ht
        rw [ht]
        rfl
      exact (h' _ _ h).trans (congrArg some (back_front y l))
  let p : leftModuleOperad.Pair.Hom x.points y.points :=
    ⟨((fun a => ((g (x.index a)).1.1.map a).map (back y (x.index a))),
      fun l => (g (y.index l)).1.1.fibre (front y l)),
      fun l => (g _).1.1.nodup_fibre _,
      fun a l => ((g _).1.1.mem_fibre a _).trans hmap.symm,
      fun a ha l hl => back_front y l ▸ ((g _).1.1.mem_of_map_eq ha (hmap.1 hl)),
      fun l hl => (g _).1.1.exists_fibre_eq
        (show back y (y.index l) (front y l) ∈ y.points.2 by rwa [back_front])⟩
  have hp : ∀ a, some (x.index a) = (p.map a).map y.index := fun a => by
    have h := (g (x.index a)).2 a
    rw [hg] at h
    rcases ht : (g (x.index a)).1.1.map a with _ | t
    · rw [ht] at h
      exact absurd ((if_pos rfl).symm.trans h) (Option.some_ne_none _)
    · change _ = (((g (x.index a)).1.1.map a).map (back y (x.index a))).map y.index
      rw [ht]
      exact congrArg some (index_back y _ t).symm
  refine ⟨⟨(⟨(p, some), hp⟩ : x.family ⟶ y.family), rfl⟩, fun i =>
    hom_ext (funext fun a => ?_) (funext fun t => ?_) (hg i).symm⟩
  · refine Option.ext fun t => ?_
    change (p.map a).bind _ = some t ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨l, hl, ht⟩
      obtain rfl := (toPushforward_map_eq_some y i l t).1 ht
      exact (congrArg (fun z : Σ j, Fin (push (FinPtd.rho.{u} n j) y).points.1 =>
        (g z.1).1.1.map a = some z.2) (front_back y i t)).mp (hmap.1 hl)
    · intro ht
      exact ⟨back y i t, hmap.2 ((congrArg
        (fun z : Σ j, Fin (push (FinPtd.rho.{u} n j) y).points.1 =>
          (g z.1).1.1.map a = some z.2) (front_back y i t)).mpr ht),
        (toPushforward_map_eq_some y i _ t).2 rfl⟩
  · change [back y i t].flatMap p.fibre = (g i).1.1.fibre t
    rw [List.flatMap_singleton]
    exact congrArg (fun z : Σ j, Fin (push (FinPtd.rho.{u} n j) y).points.1 =>
      (g z.1).1.1.fibre z.2) (front_back y i t)

/-- Every tuple of families with one member is, up to isomorphism, that of the members of one
family. -/
theorem exists_members_iso (z : Fin n → Members.{u} 1) :
    ∃ x : Members.{u} n, ∀ i, Nonempty ((pushFunctor (FinPtd.rho.{u} n i)).obj x ≅ z i) := by
  classical
  let P := Σ i, Fin (z i).points.1
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let x : Members.{u} n :=
    ⟨leftModuleOperad.Pair.mk (Fintype.card P) {t | (e.symm t).2 ∈ (z (e.symm t).1).points.2},
      fun t => (e.symm t).1⟩
  refine ⟨x, fun i => ?_⟩
  have hm : ∀ (t : Fin (Fintype.card P)) (a : Fin (z i).points.1),
      (if h : (e.symm t).1 = i then some (h ▸ (e.symm t).2) else none) = some a ↔
        t = e ⟨i, a⟩ := by
    intro t a
    generalize hs : e.symm t = s
    obtain rfl : t = e s := e.symm_apply_eq.1 hs
    obtain ⟨j, b⟩ := s
    by_cases hj : j = i
    · subst hj
      simp only [dif_pos, Option.some.injEq, e.apply_eq_iff_eq]
      exact ⟨fun h => h ▸ rfl, fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩
    · simp only [dif_neg hj, e.apply_eq_iff_eq]
      exact ⟨fun h => absurd h.symm (Option.some_ne_none _),
        fun h => absurd (congrArg Sigma.fst h) hj⟩
  let p : leftModuleOperad.Pair.Hom x.points (z i).points :=
    ⟨((fun t => if h : (e.symm t).1 = i then some (h ▸ (e.symm t).2) else none),
      fun a => [e ⟨i, a⟩]),
      fun a => List.nodup_singleton _, fun t a => List.mem_singleton.trans (hm t a).symm,
      fun t ht a ha => by
        obtain rfl := (hm t a).1 ha
        exact (congrArg (fun s : P => s.2 ∈ (z s.1).points.2) (e.symm_apply_apply ⟨i, a⟩)).mp ht,
      fun a ha => ⟨[], e ⟨i, a⟩, rfl,
        (congrArg (fun s : P => s.2 ∈ (z s.1).points.2) (e.symm_apply_apply ⟨i, a⟩)).mpr ha,
        fun _ h => absurd h List.not_mem_nil⟩⟩
  have hp : ∀ t, FinPtd.rho.{u} n i (x.index t) = (p.map t).map (z i).index := fun t => by
    change FinPtd.rho.{u} n i (e.symm t).1 = (if h : (e.symm t).1 = i then some (h ▸ (e.symm t).2)
      else none : Option (Fin (z i).points.1)).map (z i).index
    by_cases h : (e.symm t).1 = i
    · simp only [FinPtd.rho]
      rw [dif_pos h, if_pos h]
      exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    · simp only [FinPtd.rho]
      rw [dif_neg h, if_neg h]
      rfl
  exact nonempty_iso_of_isCoCartesianEdge (toPush (FinPtd.rho.{u} n i) x)
    (⟨(p, FinPtd.rho.{u} n i), hp⟩ : x.family ⟶ (z i).family) rfl
    (isCoCartesianEdge_toPush _ _)
    (isCoCartesianEdge_of_fibre_singleton _ (fun a => e ⟨i, a⟩) fun _ => rfl)

/-- A family is, up to isomorphism, the tuple of its members. -/
theorem isEquivalence_membersFunctor (n : ℕ) : (membersFunctor.{u} n).IsEquivalence where
  faithful := ⟨fun {x y f g} h => hom_ext_members fun i => by
    rw [← (existsUnique_pushMap (FinPtd.rho.{u} n i) f).choose_spec.1.2,
      ← (existsUnique_pushMap (FinPtd.rho.{u} n i) g).choose_spec.1.2]
    exact congrArg (fun φ : (membersFunctor n).obj x ⟶ (membersFunctor n).obj y =>
      toPush (FinPtd.rho.{u} n i) x ≫ (φ i).1) h⟩
  full := ⟨fun {x y} φ => by
    obtain ⟨f, hf⟩ := exists_hom_members
      (fun i => toPush (FinPtd.rho.{u} n i) x ≫ (φ i).1) fun i => funext fun a => by
        change (FinPtd.rho.{u} n i a).bind (φ i).1.1.2 = _
        rw [(φ i).2]
        exact Option.bind_fun_some _
    exact ⟨f, funext fun i => Subtype.ext ((existsUnique_pushMap _ f).choose_spec.2 (φ i).1
      ⟨(φ i).2, (hf i).symm⟩).symm⟩⟩
  essSurj := ⟨fun z => by
    obtain ⟨x, hx⟩ := exists_members_iso z
    exact ⟨x, ⟨Pi.isoMk fun i => (hx i).some⟩⟩⟩

end Members

end ModuleFamily

end ChainFactorization
