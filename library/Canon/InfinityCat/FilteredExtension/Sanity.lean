import Canon.InfinityCat.FilteredExtension
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.AlgebraicTopology.Quasicategory.IndCompletion.Sanity
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Lemmas.SatakeTheory.IndCompletion.CompactExamples
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.SetTheory.Ordinal.Family

/-!
# Tests for extensions that preserve small filtered colimits

A map that preserves all small colimits preserves the filtered ones, and conversely fails: every
map of finite chains preserves filtered colimits, the inclusion of the greatest vertex of `Δ[1]`
included, although that one loses the colimit of the empty diagram. The map of preorders from
`ℕ ∪ {∞}` to `{0, 1}` that is `1` only at `∞` does not preserve the colimit of the chain of
natural numbers. So, along the inclusion of `ℕ` in `ℕ ∪ {∞}`, its Ind-completion, the constant
functor `0` has exactly one extension that preserves filtered colimits, the constant one.
Restriction is asked up to natural equivalence: along an object an identity extends the functor
picking an isomorphic one, but a transformation that is not invertible is not enough.

Between the nerves of categories the notion is the preservation of filtered colimits of category
theory. So the forgetful functor from groups to sets qualifies, and the maps out of a set, a group
or an open set qualify exactly when it is finite, finitely presented or compact. The legs of the
image cocone count, and not only its apex, and only small diagrams count.
-/

namespace InfinityCat

namespace FilteredExtensionSanity

universe w u v

open CategoryTheory Limits Simplicial Cardinal SSet MonoidalCategory CartesianMonoidalCategory
  Opposite

/-- A map that preserves all small colimits preserves the filtered ones. -/
theorem preservesFilteredColimits_of_preservesSmallColimits {X Y : SSet.{u}} {F : X ⟶ Y}
    (h : SSet.PreservesSmallColimits.{w} F) : PreservesFilteredColimits.{w} F :=
  fun K hK p c _ hc => h K hK p c hc

/-- The identity preserves filtered colimits. -/
theorem preservesFilteredColimits_id (X : SSet.{u}) : PreservesFilteredColimits.{w} (𝟙 X) :=
  preservesFilteredColimits_of_preservesSmallColimits
    (SSet.FoundationsSanity.preservesSmallColimits_id X)

/-- Maps that preserve filtered colimits compose. -/
theorem preservesFilteredColimits_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : PreservesFilteredColimits.{w} F) (hG : PreservesFilteredColimits.{w} G) :
    PreservesFilteredColimits.{w} (F ≫ G) := fun K hK p c hf hc => by
  obtain ⟨c₁, h₁, h₂, h₃⟩ := hF K hK p c hf hc
  obtain ⟨c₂, h₄, h₅, h₆⟩ := hG K hK _ c₁ hf h₃
  refine ⟨c₂, h₄.trans (congrArg _ h₁), h₅.trans ((congrArg _ h₂).trans ?_), h₆⟩
  simp only [Functor.map_comp, NatTrans.comp_app]
  rfl

/-- A filtered simplicial set has a vertex. -/
theorem nonempty_vertex {K : SSet.{u}} (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K) :
    Nonempty (K _⦋0⦌) := by
  have hb : ∀ (n : ℕ), IsEmpty (((⊥ : K.Subcomplex) : SSet.{u}).nonDegenerate n) := fun n =>
    ⟨fun x => x.1.2⟩
  have he : IsEmpty (Σ n : ℕ, ((⊥ : K.Subcomplex) : SSet.{u}).nonDegenerate n) :=
    ⟨fun x => (hb x.1).false x.2⟩
  obtain ⟨c⟩ := hK.2 _ (⊥ : K.Subcomplex).ι (by simp [Cardinal.aleph0_pos])
  exact ⟨coconeApex c⟩

/-- Every map of finite chains preserves filtered colimits. -/
theorem preservesFilteredColimits_stdSimplex {n m : ℕ} (F : (Δ[n] : SSet.{u}) ⟶ Δ[m]) :
    PreservesFilteredColimits.{w} F := fun K _ q c hK hc => by
  have := nonempty_vertex hK
  exact ChainColimit.mapsToColimit_of_nonempty F hc

/-- The inclusion of the greatest vertex of `Δ[1]` preserves filtered colimits, but not all
small colimits. -/
theorem preservesFilteredColimits_vertex_one :
    PreservesFilteredColimits.{w}
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
      ¬ SSet.PreservesSmallColimits.{w}
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  ⟨preservesFilteredColimits_stdSimplex _,
    SSet.FoundationsSanity.not_preservesSmallColimits_vertex_one⟩

/-- The monotone map `ℕ ∪ {∞} → {0, 1}` that is `1` only at `∞`. -/
def atInfinity : WithTop ℕ →o Fin 2 where
  toFun x := if x = ⊤ then 1 else 0
  monotone' a b h := by
    by_cases hb : b = ⊤
    · simp only [hb, if_true]
      exact Fin.le_last _
    · have ha : a ≠ ⊤ := fun ha => hb (top_le_iff.1 (ha ▸ h))
      simp [ha, hb]

/-- The inclusion of `ℕ` in `ℕ ∪ {∞}`, on nerves. -/
noncomputable def chain : nerve ℕ ⟶ nerve (WithTop ℕ) :=
  nerveMap (WithTop.coe_mono (α := ℕ)).functor

/-- `∞` is the least upper bound of the natural numbers. -/
theorem isLUB_top : IsLUB (Set.range fun k : (nerve ℕ) _⦋0⦌ => nerveEquiv (chain.app _ k))
    (⊤ : WithTop ℕ) := by
  refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
  induction b with
  | top => exact le_rfl
  | coe n =>
    have h : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := hb ⟨nerveEquiv.symm (n + 1), rfl⟩
    exact absurd (WithTop.coe_le_coe.1 h) (Nat.not_succ_le_self n)

/-- A map out of `ℕ ∪ {∞}` that preserves filtered colimits and is `0` on the natural numbers
is `0` at `∞`. -/
theorem app_top_eq_zero {F : nerve (WithTop ℕ) ⟶ nerve (Fin 2)}
    (hF : PreservesFilteredColimits.{0} F)
    (h : ∀ n : ℕ, nerveEquiv (F.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (n : WithTop ℕ))) = 0) :
    nerveEquiv (F.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (⊤ : WithTop ℕ))) = 0 := by
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound chain (⊤ : WithTop ℕ) fun _ => le_top
  have hl := (isColimitCocone_nerve_iff_isLUB chain c).2 (by rw [hc]; exact isLUB_top)
  have hm := (mapsToColimit_nerve_iff_isLUB F chain c).1
    (hF _ (fun _ => inferInstance) chain c
      SSet.FoundationsSanity.isCardinalFiltered_aleph0_nerve_nat hl)
  rw [show coconeApex c = nerveEquiv.symm (⊤ : WithTop ℕ) from
    nerveEquiv.eq_symm_apply.2 hc] at hm
  refine le_antisymm (hm.2 ?_) (Fin.zero_le _)
  rintro _ ⟨k, rfl⟩
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k
  exact (h n).le

/-- The map that is `1` only at `∞` does not preserve filtered colimits. -/
theorem not_preservesFilteredColimits_atInfinity :
    ¬ PreservesFilteredColimits.{0} (nerveMap atInfinity.monotone.functor) := fun h => by
  have h0 := app_top_eq_zero h fun n => by
    change atInfinity (n : WithTop ℕ) = 0
    change (if (n : WithTop ℕ) = ⊤ then (1 : Fin 2) else 0) = 0
    simp
  change (if (⊤ : WithTop ℕ) = ⊤ then (1 : Fin 2) else 0) = 0 at h0
  simp at h0

/-! ### Ordinary categories and large diagrams -/

/-- Between the nerves of categories the notion is the preservation of filtered colimits of
category theory. -/
theorem preservesFilteredColimits_nerveMap_iff {A B : Type (max u v)} [Category.{v} A]
    [Category.{v} B] (F : A ⥤ B) :
    PreservesFilteredColimits.{v} (nerveMap F) ↔ Limits.PreservesFilteredColimits F :=
  SatakeTheory.IndCompletion.preservesFilteredColimits_nerveMap_iff F

/-- The forgetful functor from groups to sets preserves filtered colimits. -/
theorem preservesFilteredColimits_forget_group :
    PreservesFilteredColimits.{u} (nerveMap (forget GrpCat.{u})) :=
  SatakeTheory.IndCompletion.preservesFilteredColimits_nerveMap_forget_grpCat

/-- The maps out of a set preserve filtered colimits exactly when the set is finite. -/
theorem preservesFilteredColimits_maps_set_iff (X : Type u) :
    PreservesFilteredColimits.{u} (nerveMap (coyoneda.obj (op X))) ↔ Finite X :=
  SatakeTheory.IndCompletion.preservesFilteredColimits_nerveMap_coyoneda_type_iff X

/-- The homomorphisms out of a group preserve filtered colimits exactly when the group is finitely
presented. -/
theorem preservesFilteredColimits_maps_group_iff (G : GrpCat.{u}) :
    PreservesFilteredColimits.{u} (nerveMap (coyoneda.obj (op G))) ↔
      Group.IsFinitelyPresented G :=
  SatakeTheory.IndCompletion.preservesFilteredColimits_nerveMap_coyoneda_grpCat_iff G

/-- The truth value of the inclusion of an open set in another one preserves filtered colimits
exactly when the open set is compact. -/
theorem preservesFilteredColimits_inclusion_iff {X : Type} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    PreservesFilteredColimits.{0}
        (nerveMap (SatakeTheory.IndCompletion.inclusionTruth U).monotone.functor) ↔
      IsCompact (U : Set X) :=
  SatakeTheory.IndCompletion.preservesFilteredColimits_nerveMap_inclusionTruth_iff U

/-- The functor from `ℕ ∪ {∞}` to the monoid of natural numbers under multiplication that carries
the arrows from a natural number to `∞` to `0` and all others to `1`. -/
def zeroAtInfinity : WithTop ℕ ⥤ SingleObj ℕ where
  obj _ := SingleObj.star ℕ
  map {a b} _ := (if b = ⊤ ∧ a ≠ ⊤ then 0 else 1 : ℕ)
  map_id a := if_neg fun h => h.2 h.1
  map_comp {a b c} f g := by
    have hg : b = ⊤ → c = ⊤ := fun h => top_le_iff.1 (h ▸ leOfHom g)
    have hf : a = ⊤ → b = ⊤ := fun h => top_le_iff.1 (h ▸ leOfHom f)
    change (if c = ⊤ ∧ a ≠ ⊤ then 0 else 1 : ℕ) =
      (if c = ⊤ ∧ b ≠ ⊤ then 0 else 1) * (if b = ⊤ ∧ a ≠ ⊤ then 0 else 1)
    by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤ <;> by_cases hc : c = ⊤ <;> simp_all

/-- The legs of the image cocone count, and not only its apex: the functor into the natural numbers
under multiplication that is `0` on the arrows to `∞` carries the colimit `∞` of the natural
numbers to the only object there is, a colimit of the image diagram, but the legs to `0`. -/
theorem not_preservesFilteredColimits_zeroAtInfinity :
    ¬ PreservesFilteredColimits.{0} (nerveMap zeroAtInfinity) := by
  rw [preservesFilteredColimits_nerveMap_iff.{0, 0}]
  intro h
  let c : Cocone (WithTop.coe_mono (α := ℕ)).functor :=
    { pt := (⊤ : WithTop ℕ)
      ι := { app := fun _ => homOfLE le_top } }
  have hc : IsColimit c :=
    { desc := fun s => homOfLE (by
        change (⊤ : WithTop ℕ) ≤ s.pt
        induction hs : s.pt with
        | top => exact le_rfl
        | coe n =>
          have h1 : ((n + 1 : ℕ) : WithTop ℕ) ≤ s.pt := leOfHom (s.ι.app (n + 1))
          rw [hs] at h1
          exact absurd (WithTop.coe_le_coe.1 h1) (Nat.not_succ_le_self n)) }
  have h1 := isColimitOfPreserves zeroAtInfinity hc
  let s : Cocone ((WithTop.coe_mono (α := ℕ)).functor ⋙ zeroAtInfinity) :=
    { pt := SingleObj.star ℕ
      ι := { app := fun _ => (1 : ℕ)
             naturality := fun a b f => by
               change (1 : ℕ) * (if (b : WithTop ℕ) = ⊤ ∧ (a : WithTop ℕ) ≠ ⊤ then 0 else 1) = 1 * 1
               simp } }
  have h2 : (show ℕ from h1.desc s) * 0 = 1 := h1.fac s 0
  exact Nat.zero_ne_one h2

/-- The monotone map of the ordinals with `∞` to itself that fixes `∞` and is `0` on the
ordinals. -/
noncomputable def collapseOrdinals : WithTop Ordinal.{0} →o WithTop Ordinal.{0} where
  toFun := WithTop.map fun _ => 0
  monotone' := (monotone_const (c := (0 : Ordinal.{0}))).withTop_map

/-- Small filtered diagrams of ordinals are bounded, so the map that is `0` on the ordinals and
fixes `∞` preserves small filtered colimits. -/
theorem preservesFilteredColimits_collapseOrdinals :
    PreservesFilteredColimits.{0} (nerveMap collapseOrdinals.monotone.functor) := by
  intro K hK p c hf hc
  rw [mapsToColimit_nerve_iff_isLUB]
  have hl := (isColimitCocone_nerve_iff_isLUB p c).1 hc
  obtain ⟨k₀⟩ := nonempty_vertex hf
  change IsLUB (Set.range fun k : K _⦋0⦌ => collapseOrdinals (nerveEquiv (p.app _ k)))
    (collapseOrdinals (nerveEquiv (coconeApex c)))
  by_cases h : ∃ k : K _⦋0⦌, nerveEquiv (p.app _ k) = ⊤
  · obtain ⟨k, hk⟩ := h
    have ht : nerveEquiv (coconeApex c) = ⊤ := top_le_iff.1 (hk ▸ hl.1 ⟨k, rfl⟩)
    rw [ht]
    exact ⟨fun _ _ => le_top, fun b hb => (congrArg collapseOrdinals hk).ge.trans (hb ⟨k, rfl⟩)⟩
  · push Not at h
    choose f hf' using fun k => WithTop.ne_top_iff_exists.1 (h k)
    have := hK (op ⦋0⦌)
    have hb : nerveEquiv (coconeApex c) ≤ ((⨆ k, f k : Ordinal.{0}) : WithTop Ordinal.{0}) := by
      refine hl.2 ?_
      rintro _ ⟨k, rfl⟩
      exact (hf' k).ge.trans (WithTop.coe_le_coe.2 (Ordinal.le_iSup f k))
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (hb.trans_lt (WithTop.coe_lt_top _)).ne
    rw [← ha]
    refine ⟨?_, fun b hb => (congrArg collapseOrdinals (hf' k₀)).le.trans (hb ⟨k₀, rfl⟩)⟩
    rintro _ ⟨k, rfl⟩
    exact (congrArg collapseOrdinals (hf' k)).ge

/-- That map does not preserve the colimit `∞` of all ordinals, which is not a small one. -/
theorem not_preservesFilteredColimits_collapseOrdinals :
    ¬ PreservesFilteredColimits.{1} (nerveMap collapseOrdinals.monotone.functor) := by
  intro h
  let i : nerve Ordinal.{0} ⟶ nerve (WithTop Ordinal.{0}) :=
    nerveMap (WithTop.coe_mono (α := Ordinal.{0})).functor
  have ht : IsLUB (Set.range fun k : (nerve Ordinal.{0}) _⦋0⦌ => nerveEquiv (i.app _ k))
      (⊤ : WithTop Ordinal.{0}) := by
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    induction b with
    | top => exact le_rfl
    | coe a =>
      have ha : ((Order.succ a : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ a :=
        hb ⟨nerveEquiv.symm (Order.succ a), rfl⟩
      exact absurd (WithTop.coe_le_coe.1 ha) (not_le.2 (Order.lt_succ a))
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound i (⊤ : WithTop Ordinal.{0}) fun _ => le_top
  have hm := (mapsToColimit_nerve_iff_isLUB _ i c).1 (h _ (fun _ => inferInstance) i c
    ((isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS =>
      have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
      S.toFinite.bddAbove)
    ((isColimitCocone_nerve_iff_isLUB i c).2 (by rwa [hc])))
  have h0 : collapseOrdinals (nerveEquiv (coconeApex c)) ≤ (0 : WithTop Ordinal.{0}) := hm.2 (by
    rintro _ ⟨k, rfl⟩
    exact le_rfl)
  rw [hc] at h0
  exact absurd h0 (not_le.2 (WithTop.coe_lt_top 0))

/-! ### Extensions -/

/-- The constant functor `0` on `ℕ`. -/
noncomputable def zeroOnNat : nerve ℕ ⟶ nerve (Fin 2) :=
  chain ≫ SSet.const (nerveEquiv.symm (0 : Fin 2))

/-- The constant functor `0` on `ℕ ∪ {∞}` is an extension of the constant functor `0` on `ℕ`
that preserves filtered colimits. -/
theorem isFilteredExtension_const :
    IsFilteredExtension.{0} chain zeroOnNat (SSet.const (nerveEquiv.symm (0 : Fin 2))) := by
  refine ⟨fun K _ p c hK _ => ?_, areNaturallyEquivalent_refl _⟩
  have := nonempty_vertex hK
  rw [mapsToColimit_nerve_iff_isLUB]
  refine ⟨?_, fun b _ => (Fin.zero_le b : (0 : Fin 2) ≤ b)⟩
  rintro _ ⟨k, rfl⟩
  exact le_rfl

/-- Every extension of the constant functor `0` along `ℕ ⊆ ℕ ∪ {∞}` that preserves filtered
colimits is `0` at `∞`; in particular the map that is `1` only there is not one. -/
theorem app_top_of_isFilteredExtension {f : WithTop ℕ →o Fin 2}
    (hf : IsFilteredExtension.{0} chain zeroOnNat (nerveMap f.monotone.functor)) : f ⊤ = 0 := by
  obtain ⟨hF, hE⟩ := hf
  have e : chain ≫ nerveMap f.monotone.functor =
      nerveMap ((WithTop.coe_mono (α := ℕ)).functor ⋙ f.monotone.functor) := rfl
  have e' : zeroOnNat = nerveMap ((Functor.const ℕ).obj (0 : Fin 2)) := by
    apply nerve_hom_ext_of_vertices
    intro n
    rfl
  rw [e, e'] at hE
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap hE
  exact app_top_eq_zero hF fun n => le_antisymm (leOfHom (i.hom.app n)) (Fin.zero_le _)

/-- The map that is `1` only at `∞` is not the extension of the constant functor `0`. -/
theorem not_isFilteredExtension_atInfinity :
    ¬ IsFilteredExtension.{0} chain zeroOnNat (nerveMap atInfinity.monotone.functor) := fun h => by
  have h0 : (if (⊤ : WithTop ℕ) = ⊤ then (1 : Fin 2) else 0) = 0 :=
    app_top_of_isFilteredExtension h
  simp at h0

/-- An extension must restrict to the given functor: the constant functor `1` preserves filtered
colimits, but does not extend the constant functor `0`. -/
theorem not_isFilteredExtension_one :
    ¬ IsFilteredExtension.{0} chain zeroOnNat
      (nerveMap (OrderHom.const (WithTop ℕ) (1 : Fin 2)).monotone.functor) := fun h => by
  simpa using app_top_of_isFilteredExtension h

/-- The restriction has to be equivalent to the given functor: on the natural numbers the constant
functor `0` maps to the constant functor `1`, but it does not extend that functor. -/
theorem not_isFilteredExtension_zero :
    ¬ IsFilteredExtension.{0} chain (nerveMap ((Functor.const ℕ).obj (1 : Fin 2)))
      (nerveMap ((Functor.const (WithTop ℕ)).obj (0 : Fin 2))) := by
  rintro ⟨-, h⟩
  obtain ⟨e⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap
    (A := (WithTop.coe_mono (α := ℕ)).functor ⋙ (Functor.const (WithTop ℕ)).obj (0 : Fin 2)) h
  exact absurd (leOfHom (e.inv.app 0)) (by decide)

/-- Along the identity, the extensions of a functor that preserves filtered colimits include
that functor itself. -/
theorem isFilteredExtension_id {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : PreservesFilteredColimits.{w} F) : IsFilteredExtension.{w} (𝟙 X) F F :=
  ⟨hF, by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩

/-- The functor of the point that picks an object of the groupoid on two isomorphic objects. -/
noncomputable def pickObject (b : Bool) :
    nerve (Discrete PUnit.{1}) ⟶ nerve (Codiscrete Bool) :=
  nerveMap (Functor.fromPUnit (Codiscrete.mk b))

/-- An extension restricts to the given functor only up to natural equivalence: along the
inclusion of `false` among two isomorphic objects the identity extends the functor that picks
`true`. -/
theorem isFilteredExtension_isomorphic_objects :
    IsFilteredExtension.{0} (pickObject false) (pickObject true) (𝟙 _) := by
  refine ⟨preservesFilteredColimits_id _, ?_⟩
  rw [Category.comp_id]
  exact CoherentNerve.areNaturallyEquivalent_nerveMap
    (Discrete.natIso fun _ => Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true))

/-- Between the nerves of categories, an extension is a functor that preserves filtered colimits and
restricts to the given functor up to a natural isomorphism. -/
theorem isFilteredExtension_nerveMap_iff {C I E : Type (max u v)} [Category.{v} C] [Category.{v} I]
    [Category.{v} E] (j : C ⥤ I) (f : C ⥤ E) (F : I ⥤ E) :
    IsFilteredExtension.{v} (nerveMap j) (nerveMap f) (nerveMap F) ↔
      Limits.PreservesFilteredColimits F ∧ Nonempty (j ⋙ F ≅ f) := by
  rw [IsFilteredExtension, preservesFilteredColimits_nerveMap_iff.{u, v}]
  exact and_congr_right fun _ => ⟨fun h => nonempty_iso_of_areNaturallyEquivalent_nerveMap
    (A := j ⋙ F) h, fun ⟨e⟩ => CoherentNerve.areNaturallyEquivalent_nerveMap e⟩

/-- The inversion on the integers, seen as a category with one object. -/
noncomputable def inversion :
    nerve (SingleObj (Multiplicative ℤ)) ⟶ nerve (SingleObj (Multiplicative ℤ)) :=
  nerveMap (SingleObj.mapHom _ _ invMonoidHom)

/-- Equivalent values are not enough: the identity of the group of integers, seen as a category with
one object, does not extend the inversion. -/
theorem not_isFilteredExtension_inversion :
    ¬ IsFilteredExtension.{0} (𝟙 _) inversion (𝟙 _) := fun h => by
  obtain ⟨-, ⟨e⟩⟩ := (isFilteredExtension_nerveMap_iff.{0, 0} (𝟭 _) _ (𝟭 _)).1 h
  have h : (show Multiplicative ℤ from e.hom.app (SingleObj.star _)) * Multiplicative.ofAdd 1 =
      (Multiplicative.ofAdd 1)⁻¹ * (show Multiplicative ℤ from e.hom.app (SingleObj.star _)) :=
    e.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd (1 : ℤ))
  rw [mul_comm, mul_left_inj] at h
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

end FilteredExtensionSanity

end InfinityCat
