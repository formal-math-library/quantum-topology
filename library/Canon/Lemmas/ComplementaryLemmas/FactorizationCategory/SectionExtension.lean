import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.ContractibleFibresTrivial
import Canon.Lemmas.InfinityCat.MarkedDescent.InitialObject

/-!
# Extension of coCartesian sections with given values on a part

CoCartesian sections over the nerve of a category with an initial object are determined by their
values there, so there is one, up to equivalence, if the fibre over the initial object is
contractible.  If this is so on a part, then sections with given values on the part are determined
by their value at an initial object outside it.

## Main results

* `ComplementaryLemmas.extends_initialObject`, `ComplementaryLemmas.extends_bot_initialObject`: extension from an
  initial object, and from nothing.
* `ComplementaryLemmas.extends_vertex_sup_range`: extension from a part and an initial object outside it.
* `ComplementaryLemmas.exists_section_of_extends`, `ComplementaryLemmas.exists_family_of_extends`: sections, and
  families of sections with given values on a part and at a vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.MarkedPair

namespace ComplementaryLemmas

variable {X S K B : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S}

/-- If coCartesian sections extend from the empty part, there is one. -/
theorem exists_section_of_extends (h : Extends q v ⊥ ⊤) :
    ∃ s : K ⟶ X, s ≫ q = v ∧ ∀ e, IsCoCartesianEdge q (s.app _ e) := by
  have hr {Δ} (y : (rim (⊥ : K.Subcomplex) ⊤ (⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj Δ) :
      False := (mem_rim.1 y.2).2.elim id id
  obtain ⟨F, hF, -⟩ := h.2 Δ[0] ⊥
    { app Δ := ↾fun y => (hr y).elim
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun y => (hr y).elim }
    ⟨SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun y => (hr y).elim, fun e => (hr e).elim⟩
  let c : K ⟶ (over (Δ[0] : SSet.{u}) (⊤ : K.Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) fun _ _ _ => trivial
  refine ⟨c ≫ F, ?_, fun e => hF.edge _ ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩⟩
  · rw [Category.assoc, hF.comp]
    rfl
  · exact const_app_one (A := K) (K := Δ[0]) _ e

/-- If coCartesian sections over `i ≫ v` extend from the empty part, those over `v` extend to the
image of `i`. -/
theorem extends_bot_range (i : B ⟶ K) [Mono i] (h : Extends q (i ≫ v) ⊥ ⊤) :
    Extends q v ⊥ (Subcomplex.range i) :=
  h.image i (by rw [Subcomplex.image_top, bot_sup_eq]) (fun _ _ hy => hy.2) bot_le
    fun Δ _ _ _ _ e _ => (mono_iff_injective (i.app Δ)).1 inferInstance e

variable [Quasicategory S]

/-- CoCartesian sections over the nerve of a category extend from an initial object. -/
theorem extends_initialObject (hq : IsCoCartesianFibration q) {J : Type u} [Category.{0} J] {j : J}
    (hj : IsInitial j) (v : nerve J ⟶ S) :
    Extends q v (Subcomplex.range (SSet.const (nerveEquiv.symm j) : Δ[0] ⟶ nerve J)) ⊤ := by
  have := mono_of_point (SSet.const (nerveEquiv.symm j) : Δ[0] ⟶ nerve J)
  refine (descends_iff_extends hq).1 (descends_of_leftAnodyne hq ?_ v)
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) (initialContraction hj)
    (stdSimplex.isTerminalObj₀.from _) ?_ (ι₁_initialContraction hj) ?_
  · exact (ι₀_initialContraction hj).trans (comp_const _ _).symm
  · ext Δ ⟨x, t⟩
    exact (initialContraction_app_const hj t
      ((SSet.const (nerveEquiv.symm j) : Δ[0] ⟶ nerve J).app Δ x)).symm

/-- CoCartesian sections extend to a vertex if the fibre over it is contractible. -/
theorem extends_bot_vertex (hq : InnerFibration q) {x : K _⦋0⦌}
    (h : trivialFibrations (toUnit (fibre q (v.app _ x) : SSet.{u}))) :
    Extends q v ⊥ (Subcomplex.range (SSet.const x : Δ[0] ⟶ K)) := by
  refine ⟨bot_le, fun T T' f hf => ?_⟩
  let c : Δ[0] ⟶ K := SSet.const x
  let k : (T' : SSet.{u}) ⟶ (rim ⊥ (Subcomplex.range c) T' : SSet.{u}) :=
    Subcomplex.lift (lift (SSet.const x) T'.ι) (by
      rintro Δ _ ⟨t, rfl⟩
      exact mem_rim.2 ⟨⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) : (T' : SSet.{u}) ⟶ Δ[0]).app Δ t,
        rfl⟩, Or.inl t.2⟩)
  have hk : (k ≫ f) ≫ q = SSet.const (v.app _ x) := by
    refine (Category.assoc _ _ _).trans ((k ≫= hf.comp).trans ?_)
    change lift (SSet.const x) T'.ι ≫ fst _ _ ≫ v = _
    rw [lift_fst_assoc, const_comp]
  have sq : CommSq (Subcomplex.lift _ (range_le_fibre _ _ _ hk)) T'.ι
    (toUnit (fibre q (v.app _ x) : SSet.{u})) (toUnit T) := ⟨toUnit_unique _ _⟩
  have := h T'.ι (MorphismProperty.monomorphisms.infer_property _)
  have hx : (over T (Subcomplex.range c)).ι ≫ fst K T = SSet.const x := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => ?_
    obtain ⟨_, p, hp⟩ := y
    exact hp.symm
  refine ⟨(over T (Subcomplex.range c)).ι ≫ snd _ _ ≫ sq.lift ≫ (fibre q _).ι, ⟨?_, ?_⟩, ?_⟩
  · refine Eq.trans ?_ ((const_comp x v).symm.trans (congrArg (· ≫ v) hx.symm))
    simp only [Category.assoc, fibre_ι_comp, comp_const]
  · rintro ⟨⟨e, _⟩, he⟩ ⟨t, rfl⟩
    exact (congrArg (IsCoCartesianEdge q)
      (σ_naturality_apply (sq.lift ≫ (fibre q _).ι) 0 t)).mpr (isCoCartesianEdge_σ hq _)
  · intro Δ y hy
    have ht : y.2 ∈ T'.obj Δ := (mem_rim.1 hy).2.resolve_right fun h => h
    refine (congrArg (fun φ => ((fibre q _).ι.app Δ (φ.app Δ ⟨y.2, ht⟩))) sq.fac_left).trans ?_
    obtain ⟨p, hp⟩ := (mem_rim.1 hy).1
    exact congrArg (f.app Δ) (Subtype.ext (Prod.ext hp rfl))

/-- CoCartesian sections over the nerve of a category with an initial object extend from nothing if
the fibre over the initial object is contractible. -/
theorem extends_bot_initialObject (hq : IsCoCartesianFibration q) {J : Type u} [Category.{0} J]
    {j : J} (hj : IsInitial j) (v : nerve J ⟶ S)
    (h : trivialFibrations (toUnit (fibre q (v.app _ (nerveEquiv.symm j)) : SSet.{u}))) :
    Extends q v ⊥ ⊤ :=
  (extends_bot_vertex hq.1 h).trans (extends_initialObject hq hj v)

/-- CoCartesian sections extend from a vertex together with a disjoint part to which they extend
from nothing, if they extend from the vertex. -/
theorem extends_vertex_sup_range (hq : IsCoCartesianFibration q) {x : K _⦋0⦌} {A : K.Subcomplex}
    (hx : Disjoint (Subcomplex.range (SSet.const x : Δ[0] ⟶ K)) A) (hA : Extends q v ⊥ A)
    (h : Extends q v (Subcomplex.range (SSet.const x : Δ[0] ⟶ K)) ⊤) :
    Extends q v (Subcomplex.range (SSet.const x : Δ[0] ⟶ K) ⊔ A) ⊤ :=
  Extends.cancel hq (Extends.sup (by rwa [hx.eq_bot])) h le_top

/-- **Sections with given values on a part and at a vertex.** If coCartesian sections extend from
the image of `i` and a vertex outside it, families of them with the value `s` along `i` extend, with
given values at the vertex. -/
theorem exists_family_of_extends (hq : InnerFibration q) {T : SSet.{u}} {x : K _⦋0⦌} {i : B ⟶ K}
    {r : K ⟶ B} {s : B ⟶ X}
    (h : Extends q v (Subcomplex.range (SSet.const x : Δ[0] ⟶ K) ⊔ Subcomplex.range i) ⊤)
    (hx : Disjoint (Subcomplex.range (SSet.const x : Δ[0] ⟶ K)) (Subcomplex.range i))
    (hir : i ≫ r = 𝟙 B) (hs : s ≫ q = i ≫ v) (hs' : ∀ e, IsCoCartesianEdge q (s.app _ e))
    (T' : T.Subcomplex) (u : K ⊗ (T' : SSet.{u}) ⟶ X) (hu : u ≫ q = fst _ _ ≫ v)
    (hu' : ∀ (e : K _⦋1⦌) (y : (T' : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge q (u.app _ (e, (T' : SSet.{u}).σ 0 y)))
    (hus : i ▷ _ ≫ u = fst _ _ ≫ s) (b : T ⟶ X) (hb : b ≫ q = SSet.const (v.app _ x))
    (hbu : lift (SSet.const x) (𝟙 _) ≫ u = T'.ι ≫ b) :
    ∃ w : K ⊗ T ⟶ X, w ≫ q = fst _ _ ≫ v ∧
      (∀ (e : K _⦋1⦌) (y : T _⦋0⦌), IsCoCartesianEdge q (w.app _ (e, T.σ 0 y))) ∧
      i ▷ _ ≫ w = fst _ _ ≫ s ∧ lift (SSet.const x) (𝟙 _) ≫ w = b ∧ K ◁ T'.ι ≫ w = u := by
  have hxι : (over T (Subcomplex.range (SSet.const x : Δ[0] ⟶ K))).ι ≫ fst K T = SSet.const x := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => ?_
    obtain ⟨_, p, hp⟩ := y
    exact hp.symm
  have hrs : ∀ {Δ} (y : K.obj Δ), y ∈ (Subcomplex.range i).obj Δ →
      q.app Δ (s.app Δ (r.app Δ y)) = v.app Δ y := by
    rintro Δ _ ⟨a, rfl⟩
    rw [show r.app Δ (i.app Δ a) = a from ConcreteCategory.congr_hom (NatTrans.congr_app hir Δ) a]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hs Δ) a
  have h₁ : IsMarkedOver q v
      ((over T (Subcomplex.range (SSet.const x : Δ[0] ⟶ K))).ι ≫ snd _ _ ≫ b) := by
    refine ⟨?_, ?_⟩
    · refine Eq.trans ?_ ((const_comp x v).symm.trans (congrArg (· ≫ v) hxι.symm))
      simp only [Category.assoc, hb, comp_const]
    · rintro ⟨⟨e, _⟩, he⟩ ⟨t, rfl⟩
      exact (congrArg (IsCoCartesianEdge q) (σ_naturality_apply b 0 t)).mpr
        (isCoCartesianEdge_σ hq _)
  have h₂ : IsMarkedOver q v ((over T (Subcomplex.range i)).ι ≫ fst _ _ ≫ r ≫ s) := by
    refine ⟨?_, fun e _ => hs' _⟩
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => ?_
    exact hrs y.1.1 y.2
  let u' : (T'.preimage (snd K T) : SSet.{u}) ⟶ X :=
    lift ((T'.preimage (snd K T)).ι ≫ fst _ _)
      (Subcomplex.lift ((T'.preimage (snd K T)).ι ≫ snd _ _)
        (by rintro Δ _ ⟨y, rfl⟩; exact y.2)) ≫ u
  have h₃ : IsMarkedOver q v u' := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, hu, lift_fst_assoc, Category.assoc]
    · rintro ⟨⟨e, t'⟩, he⟩ ⟨t, ht⟩
      obtain ⟨y, hy⟩ := exists_eq_σ_of_app_eq T'.ι (l' := ⟨t', he⟩) ht
      exact (congrArg (fun z => IsCoCartesianEdge q (u.app _ (e, z))) hy).mpr (hu' e y)
  obtain ⟨k, hk, hk₁, hk₂⟩ := h₁.exists_glue h₂ fun Δ y hy hy' => (hx.le_bot Δ ⟨hy, hy'⟩).elim
  obtain ⟨f, hf, hf₁, hf₂⟩ := hk.exists_glue h₃ (by
    rintro Δ ⟨y, t⟩ (⟨p, hp⟩ | ⟨a, ha⟩) ht
    · obtain rfl : _ = y := hp
      exact (hk₁ Δ _ ⟨p, rfl⟩).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hbu Δ) ⟨t, ht⟩).symm
    · obtain rfl : _ = y := ha
      refine (hk₂ Δ _ ⟨a, rfl⟩).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hus Δ)
        ((a, ⟨t, ht⟩) : (B ⊗ (T' : SSet.{u})).obj Δ)).symm
      exact congrArg (s.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app hir Δ) a))
  have hle : rim (Subcomplex.range (SSet.const x : Δ[0] ⟶ K) ⊔ Subcomplex.range i) ⊤ T' ≤
      over T (Subcomplex.range (SSet.const x : Δ[0] ⟶ K)) ⊔ over T (Subcomplex.range i) ⊔
        T'.preimage (snd K T) := fun Δ y hy => (mem_rim.1 hy).2.elim Or.inr Or.inl
  obtain ⟨F, hF, hFf⟩ := h.2 T T' _ (hf.of_le hle)
  refine ⟨Subcomplex.lift (B := over T (⊤ : K.Subcomplex)) (𝟙 _) (fun _ _ _ => trivial) ≫ F,
    by rw [Category.assoc, hF.comp]; rfl, fun e y => hF.edge_pair (trivial : _ ∈ _), ?_, ?_, ?_⟩
  · ext Δ ⟨a, t⟩
    refine (hFf Δ (i.app Δ a, t) (mem_rim.2 ⟨trivial, Or.inr (Or.inr ⟨a, rfl⟩)⟩)).trans
      ((hf₁ Δ _ (Or.inr ⟨a, rfl⟩)).trans ((hk₂ Δ _ ⟨a, rfl⟩).trans ?_))
    exact congrArg (s.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app hir Δ) a)
  · ext Δ t
    let p := (SSet.const (stdSimplex.obj₀Equiv.symm 0) : T ⟶ Δ[0]).app Δ t
    exact (hFf Δ ((SSet.const x : T ⟶ K).app Δ t, t)
      (mem_rim.2 ⟨trivial, Or.inr (Or.inl ⟨p, rfl⟩)⟩)).trans
        ((hf₁ Δ _ (Or.inl ⟨p, rfl⟩)).trans (hk₁ Δ _ ⟨p, rfl⟩))
  · ext Δ ⟨y, t⟩
    exact (hFf Δ (y, t.1) (mem_rim.2 ⟨trivial, Or.inl t.2⟩)).trans (hf₂ Δ _ t.2)

end ComplementaryLemmas
