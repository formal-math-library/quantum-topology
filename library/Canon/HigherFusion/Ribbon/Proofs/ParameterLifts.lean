import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.TangleGeneral.Assembly.Proofs.CoherentSubfunctor

/-!
# Diagrams invariant in a parameter, mapped out of prisms

Let `p` send the objects of a category to simplices of parameters.  A lift of an operator
`α : [m] ⟶ p d` is an object over `d` through which the maps to `d` whose parameters factor
through `α` factor uniquely.  If every operator has a lift along which an injectively fibrant
presheaf `Z` is invariant, then maps out of the prism on `d` and `[n]` into `Z` are the values
at `d`: the prism is the union of the lifts along the chains of `p d × [n]` through the first
vertex, and unions of two such parts are pushouts along monomorphisms.

## Main definitions

* `HigherFusion.IsParameterLift`, `HigherFusion.HasInvariantLifts`
* `HigherFusion.prism`: the maps to `d` with an operator from their parameters to `[n]`.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_prismProj`
-/

open CategoryTheory Simplicial Opposite
open Canon (mapSpace)
open TangleGeneral.Coherent (part incl mono_incl isPushout_sup)

noncomputable section

namespace HigherFusion

variable {C : Type} [SmallCategory C] (p : C ⥤ SimplexCategory)

/-- A lift of the operator `α` to the parameters of `d`: a map to `d` with a factorisation of its
parameters through `α`, universal among these. -/
def IsParameterLift {d : C} {m : SimplexCategory} (α : m ⟶ p.obj d) {e : C} (ι : e ⟶ d)
    (ρ : p.obj e ⟶ m) : Prop :=
  ρ ≫ α = p.map ι ∧
    ∀ (K : C) (f : K ⟶ d) (r : p.obj K ⟶ m), r ≫ α = p.map f →
      ∃! g : K ⟶ e, g ≫ ι = f ∧ p.map g ≫ ρ = r

/-- Every operator has a lift along which the presheaf is invariant. -/
def HasInvariantLifts (Z : Cᵒᵖ ⥤ SSet.{0}) : Prop :=
  ∀ (d : C) (m : SimplexCategory) (α : m ⟶ p.obj d), ∃ (e : C) (ι : e ⟶ d) (ρ : p.obj e ⟶ m),
    IsParameterLift p α ι ρ ∧ Canon.IsWeakEquivalence (Z.map ι.op)

/-- The prism on `d` and `[n]`: the maps to `d` with an operator from their parameters to
`[n]`. -/
def prism (d : Cᵒᵖ) (n : SimplexCategory) : Cᵒᵖ ⥤ Type where
  obj K := (d ⟶ K) × (p.obj K.unop ⟶ n)
  map g := ↾fun x => (x.1 ≫ g, p.map g.unop ≫ x.2)
  map_id K := by
    refine TypeCat.homEquiv.injective (funext fun x => Prod.ext ?_ ?_)
    · exact Category.comp_id x.1
    · exact (congrArg (· ≫ x.2) (p.map_id K.unop)).trans (Category.id_comp x.2)
  map_comp g h := by
    refine TypeCat.homEquiv.injective (funext fun x => Prod.ext ?_ ?_)
    · exact (Category.assoc x.1 g h).symm
    · exact (congrArg (· ≫ x.2) (p.map_comp h.unop g.unop)).trans (Category.assoc _ _ _)

/-- The vertices of the product of the parameters of `d` with `[n]`. -/
abbrev Vertex (d : Cᵒᵖ) (n : SimplexCategory) : Type :=
  Fin ((p.obj d.unop).len + 1) × Fin (n.len + 1)

variable {p}

/-- The vertex of an element of a prism at a parameter. -/
def prismVertex {d K : Cᵒᵖ} {n : SimplexCategory} (x : (prism p d n).obj K)
    (i : Fin ((p.obj K.unop).len + 1)) : Vertex p d n :=
  ((p.map x.1.unop).toOrderHom i, x.2.toOrderHom i)

/-- The vertices of a restricted element. -/
theorem prismVertex_map {d K L : Cᵒᵖ} {n : SimplexCategory} (g : K ⟶ L)
    (x : (prism p d n).obj K) (i : Fin ((p.obj L.unop).len + 1)) :
    prismVertex ((prism p d n).map g x) i = prismVertex x ((p.map g.unop).toOrderHom i) := by
  refine Prod.ext ?_ rfl
  change (p.map (g.unop ≫ x.1.unop)).toOrderHom i = _
  rw [p.map_comp]
  rfl

variable (p)

/-- The part of a prism over a family of sets of vertices. -/
def prismPart (d : Cᵒᵖ) (n : SimplexCategory) (F : Finset (Finset (Vertex p d n))) :
    Subfunctor (prism p d n) where
  obj K := {x | ∃ c ∈ F, ∀ i, prismVertex x i ∈ c}
  map g := by
    rintro x ⟨c, hc, hx⟩
    exact ⟨c, hc, fun i => by rw [prismVertex_map]; exact hx _⟩

/-- The projection of a part of a prism to the maps to `d`. -/
def partProj (d : Cᵒᵖ) (n : SimplexCategory) (A : Subfunctor (prism p d n)) :
    part A ⟶ mapSpace.corep d :=
  Functor.whiskerRight
    ({ app := fun _ => ↾fun x => x.1.1
       naturality := fun _ _ _ => rfl } : A.toFunctor ⟶ coyoneda.obj (op d)) _

/-- Inclusions of parts commute with the projections. -/
theorem incl_partProj {d : Cᵒᵖ} {n : SimplexCategory} {A B : Subfunctor (prism p d n)}
    (h : A ≤ B) : incl h ≫ partProj p d n B = partProj p d n A :=
  rfl

/-- The parts over a union are the union of the parts. -/
theorem prismPart_insert (d : Cᵒᵖ) (n : SimplexCategory) (c : Finset (Vertex p d n))
    (F : Finset (Finset (Vertex p d n))) :
    prismPart p d n (insert c F) = prismPart p d n {c} ⊔ prismPart p d n F := by
  ext K x
  simp [prismPart]

/-- The parts over two families meet in the part over the intersections. -/
theorem prismPart_inf (d : Cᵒᵖ) (n : SimplexCategory) (c : Finset (Vertex p d n))
    (F : Finset (Finset (Vertex p d n))) :
    prismPart p d n {c} ⊓ prismPart p d n F = prismPart p d n (F.image (c ∩ ·)) := by
  ext K x
  simp only [prismPart, Finset.mem_singleton, Finset.mem_image, exists_exists_and_eq_and,
    exists_eq_left, Finset.mem_inter]
  change ((∀ i, prismVertex x i ∈ c) ∧ ∃ c' ∈ F, ∀ i, prismVertex x i ∈ c') ↔
    ∃ c' ∈ F, ∀ i, prismVertex x i ∈ c ∧ prismVertex x i ∈ c'
  exact ⟨fun ⟨h, c', h', h''⟩ => ⟨c', h', fun i => ⟨h i, h'' i⟩⟩,
    fun ⟨c', h', h''⟩ => ⟨fun i => (h'' i).1, c', h', fun i => (h'' i).2⟩⟩

variable {p}

/-- A finite chain of vertices is enumerated monotonically. -/
theorem exists_enumeration {d : Cᵒᵖ} {n : SimplexCategory} {c : Finset (Vertex p d n)}
    (hc : IsChain (· ≤ ·) (c : Set (Vertex p d n))) (hne : c.Nonempty) :
    ∃ (m : SimplexCategory) (γ₁ : m ⟶ p.obj d.unop) (γ₂ : m ⟶ n),
      (∀ j, (γ₁.toOrderHom j, γ₂.toOrderHom j) ∈ c) ∧
      ∀ (k : SimplexCategory) (r₁ : k ⟶ p.obj d.unop) (r₂ : k ⟶ n),
        (∀ i, (r₁.toOrderHom i, r₂.toOrderHom i) ∈ c) →
          ∃! r : k ⟶ m, r ≫ γ₁ = r₁ ∧ r ≫ γ₂ = r₂ := by
  let s := c.map toLex.toEmbedding
  have hs : s.card = (c.card - 1) + 1 := by
    rw [Finset.card_map]
    have := hne.card_pos
    omega
  let e := s.orderIsoOfFin hs
  have hmem : ∀ j, ofLex (e j).1 ∈ c := fun j => by
    obtain ⟨x, hx, hxj⟩ := Finset.mem_map.1 (e j).2
    rw [← hxj]
    exact hx
  have hmono : Monotone fun j => ofLex (e j).1 := fun j j' hj => by
    rcases hc.total (hmem j) (hmem j') with h | h
    · exact h
    · have : (e j).1 = (e j').1 :=
        le_antisymm (e.monotone hj) (Prod.Lex.toLex_mono h)
      exact le_of_eq (congrArg ofLex this)
  refine ⟨SimplexCategory.mk (c.card - 1),
    SimplexCategory.Hom.mk ⟨fun j => (ofLex (e j).1).1, fun _ _ h => (hmono h).1⟩,
    SimplexCategory.Hom.mk ⟨fun j => (ofLex (e j).1).2, fun _ _ h => (hmono h).2⟩,
    fun j => hmem j, fun k r₁ r₂ hr => ?_⟩
  let r₀ : Fin (k.len + 1) → Fin (c.card - 1 + 1) := fun i =>
    e.symm ⟨toLex (r₁.toOrderHom i, r₂.toOrderHom i), Finset.mem_map.2 ⟨_, hr i, rfl⟩⟩
  have hr₀ : Monotone r₀ := fun i i' h =>
    e.symm.monotone (Prod.Lex.toLex_mono
      (Prod.mk_le_mk.2 ⟨r₁.toOrderHom.monotone h, r₂.toOrderHom.monotone h⟩))
  have he : ∀ i, ofLex (e (r₀ i)).1 = (r₁.toOrderHom i, r₂.toOrderHom i) := fun i => by
    simp [r₀]
  refine ⟨SimplexCategory.Hom.mk ⟨r₀, hr₀⟩, ⟨?_, ?_⟩, ?_⟩
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      congrArg Prod.fst (he i)))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      congrArg Prod.snd (he i)))
  · rintro r ⟨h₁, h₂⟩
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    refine e.injective (Subtype.ext (ofLex.injective (?_ : ofLex _ = ofLex _)))
    refine Eq.trans ?_ (he i).symm
    rw [← h₁, ← h₂]
    rfl

/-- The part over one chain is represented by a lift. -/
theorem isWeakEquivalence_precomp_partProj_singleton {Z : Cᵒᵖ ⥤ SSet.{0}}
    (hL : HasInvariantLifts p Z) {d : Cᵒᵖ} {n : SimplexCategory} {c : Finset (Vertex p d n)}
    (hc : IsChain (· ≤ ·) (c : Set (Vertex p d n))) (hne : c.Nonempty) :
    Canon.IsWeakEquivalence (mapSpace.precomp (partProj p d n (prismPart p d n {c})) Z) := by
  obtain ⟨m, γ₁, γ₂, hγ, huniv⟩ := exists_enumeration hc hne
  obtain ⟨e, ι, ρ, ⟨hρ, hlift⟩, hZ⟩ := hL d.unop m γ₁
  let A := prismPart p d n {c}
  have hu : ((ι.op, ρ ≫ γ₂) : (prism p d n).obj (op e)) ∈ A.obj (op e) := by
    refine ⟨c, Finset.mem_singleton_self c, fun i => ?_⟩
    change ((p.map ι).toOrderHom i, (ρ ≫ γ₂).toOrderHom i) ∈ c
    rw [← hρ]
    exact hγ _
  let a : coyoneda.obj (op (op e)) ⟶ A.toFunctor :=
    { app := fun K => ↾fun g => A.toFunctor.map g ⟨_, hu⟩
      naturality := fun K L g => ConcreteCategory.hom_ext _ _ fun h =>
        Functor.map_comp_apply A.toFunctor h g ⟨_, hu⟩ }
  have hbij : ∀ K, Function.Bijective (a.app K) := fun K => by
    refine ⟨fun g g' h => ?_, fun x => ?_⟩
    · have h' : (prism p d n).map g (ι.op, ρ ≫ γ₂) = (prism p d n).map g' (ι.op, ρ ≫ γ₂) :=
        congrArg Subtype.val h
      have h₁ : g.unop ≫ ι = g'.unop ≫ ι := congrArg (fun x => x.1.unop) h'
      have h₂ : p.map g.unop ≫ ρ ≫ γ₂ = p.map g'.unop ≫ ρ ≫ γ₂ := congrArg Prod.snd h'
      obtain ⟨r, -, hr⟩ := huniv _ (p.map (g.unop ≫ ι)) (p.map g.unop ≫ ρ ≫ γ₂) (fun i => by
        rw [p.map_comp, ← hρ]
        exact hγ _)
      have e₁ : p.map g.unop ≫ ρ = p.map g'.unop ≫ ρ :=
        (hr _ ⟨by rw [p.map_comp, Category.assoc, hρ], Category.assoc _ _ _⟩).trans
          (hr _ ⟨by rw [h₁, p.map_comp, Category.assoc, hρ],
            (Category.assoc _ _ _).trans h₂.symm⟩).symm
      obtain ⟨g₀, -, hg₀⟩ := hlift K.unop (g.unop ≫ ι) (p.map g.unop ≫ ρ)
        (by rw [Category.assoc, hρ, p.map_comp])
      exact Quiver.Hom.unop_inj ((hg₀ _ ⟨rfl, rfl⟩).trans (hg₀ _ ⟨h₁.symm, e₁.symm⟩).symm)
    · obtain ⟨⟨f, q⟩, c', hc', hx⟩ := x
      obtain rfl := Finset.mem_singleton.1 hc'
      obtain ⟨r, ⟨hr₁, hr₂⟩, -⟩ := huniv _ (p.map f.unop) q fun i => hx i
      obtain ⟨g, ⟨hg₁, hg₂⟩, -⟩ := hlift K.unop f.unop r hr₁
      refine ⟨g.op, Subtype.ext (Prod.ext (Quiver.Hom.unop_inj hg₁) ?_)⟩
      change p.map g ≫ ρ ≫ γ₂ = q
      rw [← Category.assoc, hg₂, hr₂]
  have : ∀ K, IsIso (a.app K) := fun K => (isIso_iff_bijective _).2 (hbij K)
  have : IsIso a := NatIso.isIso_of_isIso_app _
  let a' : mapSpace.corep (op e) ⟶ part A :=
    Functor.whiskerRight a (Functor.const SimplexCategoryᵒᵖ)
  have ha : a' ≫ partProj p d n A = mapSpace.corepMap ι.op :=
    NatTrans.ext (funext fun K => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun g => rfl)
  have hiso : IsIso a' := inferInstance
  have hpre : IsIso (mapSpace.precomp a' Z) :=
    ⟨mapSpace.precomp (inv a') Z, by rw [← mapSpace.precomp_comp, IsIso.inv_hom_id,
      mapSpace.precomp_id], by rw [← mapSpace.precomp_comp, IsIso.hom_inv_id,
      mapSpace.precomp_id]⟩
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (mapSpace.precomp a' Z))).1 ?_
  rw [← mapSpace.precomp_comp, ha]
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (mapSpace.evalCorep (op e) Z).hom)).1 ?_
  rw [mapSpace.precomp_corepMap]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp hZ

/-- Maps out of a union of parts are equivalent to the value at `d` when those out of both parts
and out of their intersection are. -/
theorem isWeakEquivalence_precomp_partProj_sup {Z : Cᵒᵖ ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) {d : Cᵒᵖ} {n : SimplexCategory}
    {A B : Subfunctor (prism p d n)}
    (hA : Canon.IsWeakEquivalence (mapSpace.precomp (partProj p d n A) Z))
    (hB : Canon.IsWeakEquivalence (mapSpace.precomp (partProj p d n B) Z))
    (hAB : Canon.IsWeakEquivalence (mapSpace.precomp (partProj p d n (A ⊓ B)) Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (partProj p d n (A ⊔ B)) Z) := by
  have := mono_incl (inf_le_left : A ⊓ B ≤ A)
  have := mapSpace.fibration_precomp (incl (inf_le_left : A ⊓ B ≤ A)) hZ
  have := mapSpace.kanComplex (X := part B) hZ
  have := mapSpace.kanComplex (X := part (A ⊓ B)) hZ
  have hg : Canon.IsWeakEquivalence
      (mapSpace.precomp (incl (inf_le_right : A ⊓ B ≤ B)) Z) :=
    (Canon.IsWeakEquivalence.comp_iff_right hB).1 (by
      rw [← mapSpace.precomp_comp, incl_partProj]; exact hAB)
  have h := Canon.IsWeakEquivalence.of_isPullback hg
    (mapSpace.isPullback_precomp (isPushout_sup A B) Z)
  exact (Canon.IsWeakEquivalence.comp_iff_left h).1 (by
    rw [← mapSpace.precomp_comp, incl_partProj]; exact hA)

/-- Maps out of the part over finitely many chains through the first vertex are the values at
`d`. -/
theorem isWeakEquivalence_precomp_partProj {Z : Cᵒᵖ ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) (hL : HasInvariantLifts p Z) (d : Cᵒᵖ)
    (n : SimplexCategory) :
    ∀ (k : ℕ) (F : Finset (Finset (Vertex p d n))), F.card ≤ k → F.Nonempty →
      (∀ c ∈ F, IsChain (· ≤ ·) (c : Set (Vertex p d n)) ∧ (0, 0) ∈ c) →
      Canon.IsWeakEquivalence (mapSpace.precomp (partProj p d n (prismPart p d n F)) Z)
  | 0, F, hk, hne, _ => absurd hne.card_pos (by omega)
  | k + 1, F, hk, ⟨c, hc⟩, hF => by
    have h₁ := isWeakEquivalence_precomp_partProj_singleton hL (hF c hc).1 ⟨_, (hF c hc).2⟩
    rw [← Finset.insert_erase hc]
    rcases (F.erase c).eq_empty_or_nonempty with he | he
    · rw [he, insert_empty_eq]
      exact h₁
    · have hk' : (F.erase c).card ≤ k := by
        rw [Finset.card_erase_of_mem hc]
        omega
      have hF' : ∀ c' ∈ F.erase c, IsChain (· ≤ ·) (c' : Set (Vertex p d n)) ∧ (0, 0) ∈ c' :=
        fun c' h => hF c' (Finset.mem_of_mem_erase h)
      rw [prismPart_insert]
      refine isWeakEquivalence_precomp_partProj_sup hZ h₁
        (isWeakEquivalence_precomp_partProj hZ hL d n k _ hk' he hF') ?_
      rw [prismPart_inf]
      refine isWeakEquivalence_precomp_partProj hZ hL d n k _
        (Finset.card_image_le.trans hk') (he.image _) ?_
      simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun c' h => ⟨(hF' c' h).1.mono (by simp),
        Finset.mem_inter.2 ⟨(hF c hc).2, (hF' c' h).2⟩⟩

/-- Every element of a prism lies over a chain through the first vertex. -/
theorem exists_chain {d K : Cᵒᵖ} {n : SimplexCategory} (x : (prism p d n).obj K) :
    ∃ c : Finset (Vertex p d n),
      (IsChain (· ≤ ·) (c : Set (Vertex p d n)) ∧ (0, 0) ∈ c) ∧ ∀ i, prismVertex x i ∈ c := by
  classical
  refine ⟨insert (0, 0) (Finset.univ.image (prismVertex x)),
    ⟨?_, Finset.mem_insert_self _ _⟩,
    fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine IsChain.insert ?_ fun b _ _ => Or.inl ⟨Fin.zero_le b.1, Fin.zero_le b.2⟩
  exact Monotone.isChain_range fun i j h =>
    ⟨(p.map x.1.unop).toOrderHom.monotone h, x.2.toOrderHom.monotone h⟩

variable (p)

/-- The projection of a prism to the maps to `d`. -/
def prismProj (d : Cᵒᵖ) (n : SimplexCategory) :
    prism p d n ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ mapSpace.corep d :=
  Functor.whiskerRight
    ({ app := fun _ => ↾fun x => x.1
       naturality := fun _ _ _ => rfl } : prism p d n ⟶ coyoneda.obj (op d)) _

variable {p}

/-- Into an injectively fibrant presheaf with invariant lifts, the maps out of a prism are the
values at its object. -/
theorem isWeakEquivalence_precomp_prismProj {Z : Cᵒᵖ ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) (hL : HasInvariantLifts p Z) (d : Cᵒᵖ)
    (n : SimplexCategory) :
    Canon.IsWeakEquivalence (mapSpace.precomp (prismProj p d n) Z) := by
  classical
  let F : Finset (Finset (Vertex p d n)) := Finset.univ.filter fun c =>
    IsChain (· ≤ ·) (c : Set (Vertex p d n)) ∧ (0, 0) ∈ c
  let A := prismPart p d n F
  let a : A.toFunctor ⟶ prism p d n := A.ι
  have hbij : ∀ K, Function.Bijective (a.app K) := fun K => by
    refine ⟨fun x y h => Subtype.ext h, fun x => ?_⟩
    obtain ⟨c, hc, hx⟩ := exists_chain x
    exact ⟨⟨x, c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, hx⟩, rfl⟩
  have : ∀ K, IsIso (a.app K) := fun K => (isIso_iff_bijective _).2 (hbij K)
  have : IsIso a := NatIso.isIso_of_isIso_app _
  let a' : part A ⟶ prism p d n ⋙ Functor.const SimplexCategoryᵒᵖ :=
    Functor.whiskerRight a (Functor.const SimplexCategoryᵒᵖ)
  have hiso : IsIso a' := inferInstance
  have hpre : IsIso (mapSpace.precomp a' Z) :=
    ⟨mapSpace.precomp (inv a') Z, by rw [← mapSpace.precomp_comp, IsIso.inv_hom_id,
      mapSpace.precomp_id], by rw [← mapSpace.precomp_comp, IsIso.hom_inv_id,
      mapSpace.precomp_id]⟩
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (mapSpace.precomp a' Z))).1 ?_
  rw [← mapSpace.precomp_comp]
  exact isWeakEquivalence_precomp_partProj hZ hL d n _ F le_rfl
    ⟨{(0, 0)}, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
    fun c hc => (Finset.mem_filter.1 hc).2

end HigherFusion

end
