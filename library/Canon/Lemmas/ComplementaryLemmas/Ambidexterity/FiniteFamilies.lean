import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Finite families of objects of a category

For a category `V` let `ComplementaryLemmas.FiniteFamily V` be the category of finite families of objects
of `V`: a map of families is a map of the index sets together with a morphism from every member to
the member at its image. We study the functor `ComplementaryLemmas.FiniteFamily.baseFunctor` to finite sets
that remembers the index set.

* A map is Cartesian if and only if its morphisms of members are invertible
  (`ComplementaryLemmas.FiniteFamily.existsUnique_lift`,
  `ComplementaryLemmas.FiniteFamily.isIso_app_of_existsUnique`).
* A map is coCartesian if it exhibits every member of the target as the coproduct of the members
  over it (`ComplementaryLemmas.FiniteFamily.IsSum.existsUnique_desc`), and only then if `V` has finite
  coproducts (`ComplementaryLemmas.FiniteFamily.isSum_of_existsUnique`).
* Sums commute with base change (`ComplementaryLemmas.FiniteFamily.IsSum.of_isPullback`).
-/

universe u

open CategoryTheory Limits

namespace ComplementaryLemmas

/-- A finite family of objects of `V`: a finite set and an object of `V` for each of its elements.
-/
structure FiniteFamily (V : Type u) where
  /-- The index set. -/
  base : FintypeCat.Skeleton.{u}
  /-- The members. -/
  val : ULift.{u} (Fin base.len) → V

namespace FiniteFamily

variable {V : Type u} [Category.{u} V]

/-- A map of families: a map of the index sets and a morphism from every member to the member at its
image. -/
structure Hom (F G : FiniteFamily V) where
  /-- The map of the index sets. -/
  map : F.base ⟶ G.base
  /-- The morphisms of the members. -/
  app : ∀ i, F.val i ⟶ G.val (map i)

/-- Maps of families over the same map of index sets agree if their morphisms of members do. -/
theorem Hom.mk_eq {F G : FiniteFamily V} {f : F.base ⟶ G.base} {φ ψ : ∀ i, F.val i ⟶ G.val (f i)}
    (h : ∀ i, φ i = ψ i) : Hom.mk f φ = Hom.mk f ψ :=
  congrArg (Hom.mk f) (funext h)

/-- Equal maps of families over the same map of index sets have the same morphisms of members. -/
theorem Hom.app_eq {F G : FiniteFamily V} {f : F.base ⟶ G.base} {φ ψ : ∀ i, F.val i ⟶ G.val (f i)}
    (h : Hom.mk f φ = Hom.mk f ψ) (i : ULift.{u} (Fin F.base.len)) : φ i = ψ i :=
  congrFun (eq_of_heq (Hom.mk.inj h).2) i

instance : Category (FiniteFamily V) where
  Hom := Hom
  id F := ⟨𝟙 F.base, fun _ => 𝟙 _⟩
  comp f g := ⟨f.map ≫ g.map, fun i => f.app i ≫ g.app (f.map i)⟩
  id_comp f := Hom.mk_eq fun i => Category.id_comp (f.app i)
  comp_id f := Hom.mk_eq fun i => Category.comp_id (f.app i)
  assoc f g h := Hom.mk_eq fun i => Category.assoc (f.app i) (g.app _) (h.app _)

/-- The index set, as a functor. -/
def baseFunctor (V : Type u) [Category.{u} V] : FiniteFamily V ⥤ FintypeCat.Skeleton.{u} where
  obj := base
  map f := f.map

variable {F G : FiniteFamily V}

/-- A map of families is Cartesian if its morphisms of members are invertible. -/
theorem existsUnique_lift {φ : F ⟶ G} (hφ : ∀ i, IsIso (φ.app i)) {Z : FiniteFamily V} (g : Z ⟶ G)
    (w : Z.base ⟶ F.base) (h : w ≫ φ.map = g.map) :
    ∃! k : Z ⟶ F, k.map = w ∧ k ≫ φ = g := by
  obtain ⟨gm, ga⟩ := g
  obtain rfl : w ≫ φ.map = gm := h
  refine ⟨⟨w, fun i => ga i ≫ inv (φ.app (w i))⟩, ⟨rfl, Hom.mk_eq fun i => ?_⟩, ?_⟩
  · exact (Category.assoc _ _ _).trans (by rw [IsIso.inv_hom_id, Category.comp_id])
  · rintro ⟨km, ka⟩ ⟨rfl, hk⟩
    refine Hom.mk_eq fun i => ?_
    rw [← Hom.app_eq hk i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The restriction of a family along a map into its index set. -/
def restrict (G : FiniteFamily V) {x : FintypeCat.Skeleton.{u}} (f : x ⟶ G.base) :
    FiniteFamily V :=
  ⟨x, fun i => G.val (f i)⟩

/-- The Cartesian map from the restriction of a family. -/
def restrictHom (G : FiniteFamily V) {x : FintypeCat.Skeleton.{u}} (f : x ⟶ G.base) :
    G.restrict f ⟶ G :=
  ⟨f, fun _ => 𝟙 _⟩

/-- The morphisms of members of the Cartesian map from a restriction are invertible. -/
theorem isIso_restrictHom_app (G : FiniteFamily V) {x : FintypeCat.Skeleton.{u}} (f : x ⟶ G.base)
    (i : ULift.{u} (Fin x.len)) : IsIso ((G.restrictHom f).app i) :=
  inferInstanceAs (IsIso (𝟙 _))

/-- A map of families is a *sum map* if every member of the target is the coproduct of the members
that are sent to it. -/
def IsSum (φ : F ⟶ G) : Prop :=
  ∀ (j : ULift.{u} (Fin G.base.len)) (w : V), Function.Bijective
    fun (m : G.val j ⟶ w) (i : {i // φ.map i = j}) =>
      φ.app i ≫ eqToHom (congrArg G.val i.2) ≫ m

/-- A sum map is coCartesian. -/
theorem IsSum.existsUnique_desc {φ : F ⟶ G} (hφ : IsSum φ) {Z : FiniteFamily V} (g : F ⟶ Z)
    (w : G.base ⟶ Z.base) (h : φ.map ≫ w = g.map) :
    ∃! k : G ⟶ Z, k.map = w ∧ φ ≫ k = g := by
  obtain ⟨gm, ga⟩ := g
  obtain rfl : φ.map ≫ w = gm := h
  choose k hk using fun j => (hφ j (Z.val (w j))).2
    fun i => ga i ≫ eqToHom (congrArg (fun j => Z.val (w j)) i.2)
  refine ⟨⟨w, k⟩, ⟨rfl, Hom.mk_eq fun i => ?_⟩, ?_⟩
  · have := congrFun (hk (φ.map i)) ⟨i, rfl⟩
    simpa using this
  · rintro ⟨km, ka⟩ ⟨rfl, hk'⟩
    refine Hom.mk_eq fun j => (hφ j _).1 ?_
    refine (funext fun i => ?_).trans (hk j).symm
    obtain ⟨i, rfl⟩ := i
    have := Hom.app_eq hk' i
    simpa using this

/-- Equal maps of families have the same morphisms of members. -/
theorem app_congr {φ ψ : F ⟶ G} (h : φ = ψ) (i : ULift.{u} (Fin F.base.len)) :
    φ.app i = ψ.app i ≫ eqToHom (congrArg (fun θ : F ⟶ G => G.val (θ.map i)) h.symm) := by
  subst h
  exact (Category.comp_id _).symm

/-- The morphisms of members of an isomorphism are isomorphisms. -/
theorem isIso_app (φ : F ⟶ G) [IsIso φ] (i : ULift.{u} (Fin F.base.len)) : IsIso (φ.app i) := by
  have h₁ : φ.app i ≫ (inv φ).app (φ.map i) = 𝟙 _ ≫ eqToHom _ :=
    app_congr (IsIso.hom_inv_id φ) i
  have h₂ : (inv φ).app (φ.map i) ≫ φ.app _ = 𝟙 _ ≫ eqToHom _ :=
    app_congr (IsIso.inv_hom_id φ) (φ.map i)
  have i₁ : IsIso (φ.app i ≫ (inv φ).app (φ.map i)) := by rw [h₁]; infer_instance
  have i₂ : IsIso ((inv φ).app (φ.map i) ≫ φ.app _) := by rw [h₂]; infer_instance
  have : Mono ((inv φ).app (φ.map i)) := mono_of_mono _ (φ.app _)
  have : IsSplitEpi ((inv φ).app (φ.map i)) :=
    ⟨⟨inv (φ.app i ≫ (inv φ).app (φ.map i)) ≫ φ.app i, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  have := isIso_of_mono_of_isSplitEpi ((inv φ).app (φ.map i))
  exact IsIso.of_isIso_comp_right _ ((inv φ).app (φ.map i))

/-- A map of families that is Cartesian over the index sets has invertible morphisms of members. -/
theorem isIso_app_of_existsUnique {φ : F ⟶ G} (h : ∀ ⦃Z : FiniteFamily V⦄ (g : Z ⟶ G)
    (w : Z.base ⟶ F.base), w ≫ φ.map = g.map → ∃! k : Z ⟶ F, k.map = w ∧ k ≫ φ = g)
    (i : ULift.{u} (Fin F.base.len)) : IsIso (φ.app i) := by
  obtain ⟨k, ⟨hk, hkφ⟩, -⟩ := h (G.restrictHom φ.map) (𝟙 _) (Category.id_comp _)
  obtain ⟨l, hl, hlφ⟩ : ∃ l : F ⟶ G.restrict φ.map, (l.map = 𝟙 _ ∧ l ≫ G.restrictHom φ.map = φ) ∧
      ∀ i, IsIso (l.app i) → IsIso (φ.app i) :=
    ⟨⟨𝟙 _, φ.app⟩, ⟨rfl, Hom.mk_eq fun i => Category.comp_id (φ.app i)⟩, fun _ => id⟩
  have : IsIso l := ⟨k, (h φ (𝟙 _) (Category.id_comp _)).unique
    ⟨(congrArg₂ (· ≫ ·) hl.1 hk).trans (Category.comp_id _), by rw [Category.assoc, hkφ, hl.2]⟩
    ⟨rfl, Category.id_comp _⟩,
    (existsUnique_lift (φ := G.restrictHom φ.map) (G.isIso_restrictHom_app φ.map)
      (G.restrictHom φ.map) (𝟙 _) (Category.id_comp _)).unique
      ⟨(congrArg₂ (· ≫ ·) hk hl.1).trans (Category.comp_id _), by rw [Category.assoc, hl.2, hkφ]⟩
      ⟨rfl, Category.id_comp _⟩⟩
  exact hlφ i (isIso_app l i)

/-- The map of the index sets of an isomorphism is bijective. -/
theorem bijective_map (φ : F ⟶ G) [IsIso φ] : Function.Bijective φ.map :=
  Function.bijective_iff_has_inverse.2 ⟨(inv φ).map,
    congrFun (congrArg (fun θ : F ⟶ F => θ.map) (IsIso.hom_inv_id φ)),
    congrFun (congrArg (fun θ : G ⟶ G => θ.map) (IsIso.inv_hom_id φ))⟩

/-- A sum map followed by an isomorphism is a sum map. -/
theorem IsSum.comp_isIso {H : FiniteFamily V} {φ : F ⟶ G} (hφ : IsSum φ) (l : G ⟶ H) [IsIso l] :
    IsSum (φ ≫ l) := by
  intro j w
  obtain ⟨j, rfl⟩ := (bijective_map l).2 j
  have := isIso_app l j
  have e (m : H.val (l.map j) ⟶ w) (i : ULift.{u} (Fin F.base.len)) (hi : φ.map i = j) :
      (φ ≫ l).app i ≫ eqToHom (congrArg (fun j => H.val (l.map j)) hi) ≫ m =
        φ.app i ≫ eqToHom (congrArg G.val hi) ≫ l.app j ≫ m := by
    subst hi
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  refine ⟨fun m m' h => (cancel_epi (l.app j)).1 ((hφ j w).1 (funext fun i => ?_)), fun ψ => ?_⟩
  · exact (e m i i.2).symm.trans ((congrFun h ⟨i, congrArg l.map i.2⟩).trans (e m' i i.2))
  · obtain ⟨n, hn⟩ := (hφ j w).2 fun i => ψ ⟨i, congrArg l.map i.2⟩
    refine ⟨inv (l.app j) ≫ n, funext fun i => ?_⟩
    have hi : φ.map i = j := (bijective_map l).1 i.2
    refine (e _ i hi).trans ?_
    rw [IsIso.hom_inv_id_assoc]
    exact congrFun hn ⟨i, hi⟩

/-- **Base change for families**: over a pullback square of index sets, the base change of a sum map
along a Cartesian map is a sum map. -/
theorem IsSum.of_isPullback {c'' c d e : FiniteFamily V} {a : c'' ⟶ c} {b' : c ⟶ d} {b : c'' ⟶ e}
    {a' : e ⟶ d} (h : a ≫ b' = b ≫ a')
    (hp : ∀ i j, b'.map i = a'.map j → ∃! k, a.map k = i ∧ b.map k = j)
    (ha : ∀ i, IsIso (a.app i)) (ha' : ∀ i, IsIso (a'.app i)) (hb' : IsSum b') : IsSum b := by
  intro j w
  have := ha' j
  have key (k : ULift.{u} (Fin c''.base.len)) (hk : b.map k = j)
      (hk' : b'.map (a.map k) = a'.map j) (m : e.val j ⟶ w) :
      a.app k ≫ b'.app (a.map k) ≫ eqToHom (congrArg d.val hk') ≫ inv (a'.app j) ≫ m =
        b.app k ≫ eqToHom (congrArg e.val hk) ≫ m := by
    subst hk
    have hc : a.app k ≫ b'.app (a.map k) = (b.app k ≫ a'.app (b.map k)) ≫ eqToHom _ :=
      app_congr h k
    rw [← Category.assoc, hc]
    simp
  refine ⟨fun m m' hm => ?_, fun n => ?_⟩
  · refine (cancel_epi (inv (a'.app j))).1 ((hb' _ w).1 (funext fun ⟨i, hi⟩ => ?_))
    obtain ⟨k, ⟨rfl, hk⟩, -⟩ := hp i j hi
    have := ha k
    exact (cancel_epi (a.app k)).1 ((key k hk hi m).trans
      ((congrFun hm ⟨k, hk⟩).trans (key k hk hi m').symm))
  · have hψ : ∀ i : {i // b'.map i = a'.map j}, ∃ ψ : c.val i ⟶ w,
        ∀ (k) (h₁ : a.map k = i) (h₂ : b.map k = j),
          a.app k ≫ eqToHom (congrArg c.val h₁) ≫ ψ = n ⟨k, h₂⟩ := by
      rintro ⟨i, hi⟩
      obtain ⟨k, ⟨rfl, hk⟩, hu⟩ := hp i j hi
      have := ha k
      refine ⟨inv (a.app k) ≫ n ⟨k, hk⟩, fun k' h₁ h₂ => ?_⟩
      obtain rfl := hu k' ⟨h₁, h₂⟩
      simp
    choose ψ hψ using hψ
    obtain ⟨m, hm⟩ := (hb' _ w).2 ψ
    refine ⟨a'.app j ≫ m, funext fun ⟨k, hk⟩ => ?_⟩
    have hk' : b'.map (a.map k) = a'.map j :=
      (congrFun (congrArg (fun θ : c'' ⟶ d => θ.map) h) k).trans (congrArg a'.map hk)
    refine (key k hk hk' _).symm.trans ?_
    rw [IsIso.inv_hom_id_assoc]
    refine (congrArg (a.app k ≫ ·) (congrFun hm ⟨_, hk'⟩)).trans ?_
    simpa using hψ ⟨_, hk'⟩ k rfl hk

section

variable [HasFiniteCoproducts V]

/-- The family of the coproducts over the fibres of a map out of the index set. -/
noncomputable def sum (F : FiniteFamily V) {y : FintypeCat.Skeleton.{u}} (f : F.base ⟶ y) :
    FiniteFamily V :=
  ⟨y, fun j => ∐ fun i : {i // f i = j} => F.val i⟩

/-- The map of a family to the coproducts over the fibres. -/
noncomputable def sumHom (F : FiniteFamily V) {y : FintypeCat.Skeleton.{u}} (f : F.base ⟶ y) :
    F ⟶ F.sum f :=
  ⟨f, fun i => Sigma.ι (fun i' : {i' // f i' = f i} => F.val i') ⟨i, rfl⟩⟩

/-- The map of a family to the coproducts over the fibres is a sum map. -/
theorem isSum_sumHom (F : FiniteFamily V) {y : FintypeCat.Skeleton.{u}} (f : F.base ⟶ y) :
    IsSum (F.sumHom f) := by
  intro j w
  have e (i : {i // f i = j}) : (F.sumHom f).app i ≫ eqToHom (congrArg (F.sum f).val i.2) =
      Sigma.ι (fun i : {i // f i = j} => F.val i) i := by
    obtain ⟨i, rfl⟩ := i
    exact Category.comp_id _
  refine ⟨fun m m' h => Sigma.hom_ext _ _ fun i => ?_, fun ψ => ⟨Sigma.desc ψ, funext fun i => ?_⟩⟩
  · exact (congrArg (· ≫ m) (e i)).symm.trans ((Category.assoc _ _ _).trans ((congrFun h i).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m') (e i)))))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Sigma.desc ψ) (e i)).trans (Sigma.ι_desc ψ i))

/-- A map of families that is coCartesian over the index sets is a sum map. -/
theorem isSum_of_existsUnique {φ : F ⟶ G} (h : ∀ ⦃Z : FiniteFamily V⦄ (g : F ⟶ Z)
    (w : G.base ⟶ Z.base), φ.map ≫ w = g.map → ∃! k : G ⟶ Z, k.map = w ∧ φ ≫ k = g) :
    IsSum φ := by
  have hs := F.isSum_sumHom φ.map
  obtain ⟨k, ⟨hk, hkφ⟩, -⟩ := h (F.sumHom φ.map) (𝟙 _) (Category.comp_id _)
  obtain ⟨l, ⟨hl, hlφ⟩, -⟩ := hs.existsUnique_desc φ (𝟙 _) (Category.comp_id _)
  have : IsIso l := ⟨k, (hs.existsUnique_desc (F.sumHom φ.map) (𝟙 _) (Category.comp_id _)).unique
    ⟨(congrArg₂ (· ≫ ·) hl hk).trans (Category.comp_id _), by rw [← Category.assoc, hlφ, hkφ]⟩
    ⟨rfl, Category.comp_id _⟩, (h φ (𝟙 _) (Category.comp_id _)).unique
    ⟨(congrArg₂ (· ≫ ·) hk hl).trans (Category.comp_id _), by rw [← Category.assoc, hkφ, hlφ]⟩
    ⟨rfl, Category.comp_id _⟩⟩
  have := hs.comp_isIso l
  rwa [hlφ] at this

end

end FiniteFamily

end ComplementaryLemmas
