/-
Embeddings of finitely many half planes in finitely many, and how they are generated.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Families
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations

/-!
# Morphisms of families of half planes

A morphism from `m` to `n` half planes drops some of the `m` and embeds the others positively and
disjointly in the `n`.  Up to paths all of them are composed of injective renumberings, of two
discs side by side in one, and of forgetting a half plane.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.Mor m n`: the morphisms, a topological space.
* `Mor.comp`, `Mor.id`: composition and identities, strictly associative and unital.
* `Mor.inert`, `Mor.ofConfig`: renumberings and configurations of round discs.

## Main results

* `Mor.joined_of_index_eq`: morphisms with the same index are joined by a path.
* `Mor.induction`: a property kept along paths and by precomposition with generators holds for all.
-/

open Set Topology Metric Canon
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

/-- The morphisms from `m` to `n` half planes: for each source a target or none, and for each
target a family of discs. -/
abbrev Mor (m n : ℕ) : Type :=
  Σ p : Fin m → Option (Fin n), ∀ j : Fin n, Emb {i : Fin m // p i = some j}

namespace Emb

variable {K L N : Type} [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L]
  [DiscreteTopology L] [TopologicalSpace N] [DiscreteTopology N]

/-- Families indexed by a finite type are joined by paths. -/
theorem joined [Finite K] (e e' : Emb K) : Joined e e' := by
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin K
  have h : Joined (X := DiscEmbeddings orientation r) (select q.symm q.symm.injective e)
      (select q.symm q.symm.injective e') := PathConnectedSpace.joined _ _
  obtain ⟨γ⟩ := h
  exact ⟨(γ.map (select q q.injective).continuous).cast
    (ext' fun i z => congrArg (fun j => e.1 (j, z)) (q.symm_apply_apply i).symm)
    (ext' fun i z => congrArg (fun j => e'.1 (j, z)) (q.symm_apply_apply i).symm)⟩

/-- There are families indexed by any finite type. -/
instance nonempty [Finite K] : Nonempty (Emb K) := by
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin K
  obtain ⟨e⟩ := (inferInstance : PathConnectedSpace (DiscEmbeddings orientation r)).nonempty
  exact ⟨select q q.injective e⟩

end Emb

namespace Mor

variable {k l m n : ℕ}

/-- The target of a source. -/
abbrev index (f : Mor m n) : Fin m → Option (Fin n) := f.1

/-- The disc of a source in its target. -/
def disc (f : Mor m n) (i : Fin m) (j : Fin n) (h : f.index i = some j) :
    C(PlaneDisc, Carrier) :=
  (f.2 j).1.comp ⟨Prod.mk ⟨i, h⟩, Continuous.prodMk_right _⟩

/-- Morphisms with the same index and the same discs are equal. -/
theorem ext {f g : Mor m n} (h : f.index = g.index)
    (hd : ∀ i j hf hg z, f.disc i j hf z = g.disc i j hg z) : f = g := by
  obtain ⟨p, F⟩ := f
  obtain ⟨q, G⟩ := g
  obtain rfl : p = q := h
  exact Sigma.ext rfl (heq_of_eq (funext fun j => Emb.ext' fun i z => hd i.1 j i.2 i.2 z))

/-- A source of a composite, with the source in the middle. -/
def mid (p : Fin l → Option (Fin m)) (q : Fin m → Option (Fin n)) (x : Fin n)
    (i : {i : Fin l // (p i).bind q = some x}) :
    Σ j : {j : Fin m // q j = some x}, {i : Fin l // p i = some j.1} :=
  have hs : (p i.1).isSome := by
    obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 i.2
    rw [hj]
    rfl
  ⟨⟨(p i.1).get hs, by
      obtain ⟨j, hj, hq⟩ := Option.bind_eq_some_iff.1 i.2
      simpa [hj] using hq⟩, i.1, (Option.some_get hs).symm⟩

/-- The middle of a source whose image is known. -/
theorem mid_eq {p : Fin l → Option (Fin m)} {q : Fin m → Option (Fin n)} {x : Fin n}
    (i : {i : Fin l // (p i).bind q = some x}) {j : Fin m} (hj : p i.1 = some j)
    (hx : q j = some x) : mid p q x i = ⟨⟨j, hx⟩, i.1, hj⟩ := by
  obtain ⟨y, hy⟩ : ∃ y, y = (mid p q x i).1 := ⟨_, rfl⟩
  obtain rfl : j = (mid p q x i).1.1 :=
    Option.some_injective _ (hj.symm.trans (mid p q x i).2.2)
  rfl

theorem injective_mid (p : Fin l → Option (Fin m)) (q : Fin m → Option (Fin n)) (x : Fin n) :
    Function.Injective (mid p q x) :=
  fun _ _ h => Subtype.ext (congrArg
    (fun w : Σ j : {j : Fin m // q j = some x}, {i : Fin l // p i = some j.1} => (w.2 : Fin l)) h)

/-- Composition: discs substituted in discs. -/
def comp (f : Mor l m) (g : Mor m n) : Mor l n :=
  ⟨fun i => (f.index i).bind g.index, fun x => Emb.select (mid f.index g.index x)
    (injective_mid _ _ x) (Emb.substitute (g.2 x, fun j => f.2 j.1))⟩

theorem index_comp (f : Mor l m) (g : Mor m n) (i : Fin l) :
    (f.comp g).index i = (f.index i).bind g.index :=
  rfl

/-- The discs of a composite. -/
theorem disc_comp (f : Mor l m) (g : Mor m n) {i : Fin l} {j : Fin m} {x : Fin n}
    (hi : f.index i = some j) (hj : g.index j = some x) (h : (f.comp g).index i = some x)
    (z : PlaneDisc) :
    (f.comp g).disc i x h z = g.disc j x hj (toDisc (f.disc i j hi z)) :=
  congrArg (fun q => (Emb.substitute (g.2 x, fun j => f.2 j.1)).1 (q, z))
    (mid_eq (⟨i, h⟩ : {i : Fin l // (f.index i).bind g.index = some x}) hi hj)

/-- A source of a composite has a source in the middle. -/
theorem exists_of_index_comp (f : Mor l m) (g : Mor m n) {i : Fin l} {x : Fin n}
    (h : (f.comp g).index i = some x) : ∃ j, f.index i = some j ∧ g.index j = some x :=
  Option.bind_eq_some_iff.1 h

/-- Composition is associative. -/
theorem comp_assoc (f : Mor k l) (g : Mor l m) (h : Mor m n) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (funext fun i => ?_) fun i x h₁ h₂ z => ?_
  · show ((f.index i).bind g.index).bind h.index = _
    rw [Option.bind_assoc]
    rfl
  obtain ⟨j, hj, hx⟩ := exists_of_index_comp _ _ h₁
  obtain ⟨a, ha, hb⟩ := exists_of_index_comp _ _ hj
  have hax : (g.comp h).index a = some x :=
    (congrArg (Option.bind · h.index) hb).trans hx
  rw [disc_comp _ _ hj hx, disc_comp _ _ ha hb, disc_comp _ _ ha hax, disc_comp _ _ hb hx]

/-- Sources with one unique source in every target. -/
def IsInert (p : Fin m → Option (Fin n)) : Prop :=
  ∀ j, ∃! i, p i = some j

/-- The unique source of a target. -/
@[implicit_reducible]
def IsInert.unique {p : Fin m → Option (Fin n)} (h : IsInert p) (j : Fin n) :
    Unique {i : Fin m // p i = some j} where
  default := ⟨(h j).choose, (h j).choose_spec.1⟩
  uniq i := Subtype.ext ((h j).choose_spec.2 i.1 i.2)

/-- The morphism keeping chosen sources whole. -/
def inert (p : Fin m → Option (Fin n)) (h : IsInert p) : Mor m n :=
  ⟨p, fun j => @Emb.one _ _ _ (h.unique j)⟩

theorem index_inert (p : Fin m → Option (Fin n)) (h : IsInert p) : (inert p h).index = p :=
  rfl

@[simp]
theorem disc_inert (p : Fin m → Option (Fin n)) (h : IsInert p) {i : Fin m} {j : Fin n}
    (hi : p i = some j) (z : PlaneDisc) : (inert p h).disc i j hi z = toDisc.symm z :=
  rfl

theorem isInert_some : IsInert (some : Fin n → Option (Fin n)) :=
  fun j => ⟨j, rfl, fun _ h => Option.some_injective _ h⟩

/-- The identity. -/
abbrev id (n : ℕ) : Mor n n :=
  inert some isInert_some

theorem id_comp (g : Mor m n) : (id m).comp g = g :=
  ext rfl fun i x h₁ h₂ z => by
    rw [disc_comp (id m) g (j := i) rfl h₂]
    exact congrArg (g.disc i x h₂) (toDisc.apply_symm_apply z)

theorem comp_id (f : Mor m n) : f.comp (id n) = f :=
  ext (funext fun i => Option.bind_fun_some _) fun i x h₁ h₂ z => by
    rw [disc_comp f (id n) (j := x) h₂ rfl]
    exact toDisc.symm_apply_apply _

/-- Composition is continuous in the first morphism. -/
def postMap (g : Mor m n) : C(Mor l m, Mor l n) where
  toFun f := f.comp g
  continuous_toFun := continuous_sigma fun p =>
    Continuous.comp (g := Sigma.mk (β := fun q : Fin l → Option (Fin n) =>
      ∀ x, Emb {i : Fin l // q i = some x}) fun i => (p i).bind g.index)
      continuous_sigmaMk (continuous_pi fun x =>
    (Emb.select (mid p g.index x) (injective_mid _ _ x)).continuous.comp
      (Emb.substitute.continuous.comp
        (continuous_const.prodMk (continuous_pi fun j => continuous_apply j.1))))

/-- Composition is continuous in the second morphism. -/
def preMap (f : Mor l m) : C(Mor m n, Mor l n) where
  toFun g := f.comp g
  continuous_toFun := continuous_sigma fun q => by
    show Continuous fun G : ∀ x, Emb {i : Fin m // q i = some x} =>
      (⟨fun i => (f.index i).bind q, fun x => Emb.select (mid f.index q x) (injective_mid _ _ x)
        (Emb.substitute (G x, fun j => f.2 j.1))⟩ : Mor l n)
    exact continuous_sigmaMk.comp (continuous_pi fun x =>
      (Emb.select (mid f.index q x) (injective_mid _ _ x)).continuous.comp
        (Emb.substitute.continuous.comp ((continuous_apply x).prodMk continuous_const)))

/-- The index is locally constant. -/
theorem isLocallyConstant_index : IsLocallyConstant fun f : Mor m n => f.index :=
  fun s => isOpen_sigma_iff.2 fun p => by
    by_cases hp : p ∈ s
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun _ => hp
    · convert isOpen_empty
      exact Set.eq_empty_of_forall_notMem fun _ => hp

/-- The index is constant along paths. -/
theorem index_path {f g : Mor m n} (γ : Path f g) (t : I) : (γ t).index = f.index :=
  ((isLocallyConstant_index.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace t 0).trans
    (congrArg index γ.source)

/-- Joined morphisms have the same index. -/
theorem index_eq_of_joined {f g : Mor m n} (h : Joined f g) : f.index = g.index :=
  ((index_path h.somePath 1).symm.trans (congrArg index h.somePath.target))

/-- Morphisms with the same index are joined. -/
theorem joined_of_index_eq {f g : Mor m n} (h : f.index = g.index) : Joined f g := by
  obtain ⟨p, F⟩ := f
  obtain ⟨q, G⟩ := g
  obtain rfl : p = q := h
  exact ⟨(Path.pi fun j => (Emb.joined (F j) (G j)).somePath).map continuous_sigmaMk⟩

section OfConfig

variable {s r : ℕ} (c : DiscConfiguration s r)

/-- The small discs in one of the containing discs, on the half plane. -/
def configEmb (j : Fin r) : Emb {i : Fin s // some (c.target i) = some j} :=
  ⟨⟨fun q => toDisc.symm (c.toFun (q.1.1, q.2)).2,
      toDisc.symm.continuous.comp (continuous_snd.comp (c.continuous_toFun.comp
        (((continuous_of_discreteTopology (f := Subtype.val)).comp continuous_fst).prodMk
          continuous_snd)))⟩,
    toDisc.symm.isOpenEmbedding.comp (.of_continuous_injective_isOpenMap
      (continuous_snd.comp (c.continuous_toFun.comp
        (((continuous_of_discreteTopology (f := Subtype.val)).comp continuous_fst).prodMk
          continuous_snd)))
      (fun a b h => by
        have h' := c.injective_toFun (a₁ := (a.1.1, a.2)) (a₂ := (b.1.1, b.2))
          (Prod.ext (Option.some_injective _ (a.1.2.trans b.1.2.symm)) h)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg Prod.snd h' :))
      (isOpenMap_snd.comp (c.isOpenEmbedding_toFun.isOpenMap.comp
        (((IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
          Subtype.val_injective fun _ _ => isOpen_discrete _).prodMap
            (Homeomorph.refl _).isOpenEmbedding).isOpenMap)))),
    fun i _ hz =>
      (({ target := fun _ => 0
          centre := fun _ => c.centre i.1
          scale := fun _ => c.scale i.1
          scale_ne_zero := fun _ => c.scale_ne_zero _
          inside := fun _ => c.inside _
          separated := fun a b hab => absurd (Subsingleton.elim a b) hab } :
            DiscConfiguration 1 1).precomp whole).2.2 0 _ hz⟩

/-- A configuration of round discs as a morphism. -/
def ofConfig : Mor s r :=
  ⟨fun i => some (c.target i), configEmb c⟩

theorem disc_ofConfig (i : Fin s) (j : Fin r) (h : (ofConfig c).index i = some j) (z : PlaneDisc) :
    (ofConfig c).disc i j h z = toDisc.symm (c.toFun (i, z)).2 :=
  rfl

end OfConfig

/-- The inverse of a bijection keeps everything. -/
theorem isInert_equiv (e : Fin m ≃ Fin n) : IsInert fun i => some (e i) :=
  fun j => ⟨e.symm j, congrArg some (e.apply_symm_apply j),
    fun _ h => e.injective ((Option.some_injective _ h).trans (e.apply_symm_apply j).symm)⟩

/-- All places but one are kept. -/
theorem isInert_succAbove (a : Fin (m + 1)) : IsInert fun i => finSuccEquiv' a i :=
  fun j => ⟨a.succAbove j, finSuccEquiv'_succAbove a j, fun i h =>
    ((finSuccEquiv' a).symm_apply_apply i).symm.trans
      ((congrArg (finSuccEquiv' a).symm h).trans (finSuccEquiv'_symm_some a j))⟩

variable {P : ∀ {m n : ℕ}, Mor m n → Prop}

/-- A property kept along paths and by precomposing with keeping, splitting and forgetting holds
for all morphisms if it holds for identities. -/
theorem induction (id : ∀ n, P (Mor.id n)) (path : ∀ {m n} {f g : Mor m n}, Joined f g → P f → P g)
    (inert : ∀ {l m n} (p : Fin l → Option (Fin m)) (h : IsInert p) (f : Mor m n),
      P f → P ((Mor.inert p h).comp f))
    (pair : ∀ {r n} (f : Mor (r + 1) n), P f → P ((ofConfig (DiscConfiguration.pair r)).comp f))
    (drop : ∀ {r n} (f : Mor (r + 1) n), P f → P ((ofConfig (DiscConfiguration.drop r)).comp f))
    {m n : ℕ} (f : Mor m n) : P f := by
  suffices h : ∀ m (p : Fin m → Option (Fin n)), ∃ f : Mor m n, f.index = p ∧ P f by
    obtain ⟨g, hg, hP⟩ := h m f.index
    exact path (joined_of_index_eq hg) hP
  clear f m
  -- an injective total index: add the missing targets, the bijective ones are kept
  have inj : ∀ d m, m + d = n → ∀ t : Fin m → Fin n, Function.Injective t →
      ∃ f : Mor m n, f.index = (fun i => some (t i)) ∧ P f := by
    intro d
    induction d with
    | zero =>
      rintro m rfl t ht
      exact ⟨_, funext fun i => rfl, inert (fun i => some (t i))
        (isInert_equiv (Equiv.ofBijective t (Finite.injective_iff_bijective.1 ht))) _ (id _)⟩
    | succ d ih =>
      intro m hm t ht
      obtain ⟨a, ha⟩ : ∃ a, a ∉ Set.range t := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        have := Fintype.card_le_of_surjective t hall
        simp at this
        omega
      obtain ⟨g, hg, hP⟩ := ih (m + 1) (by omega) (Fin.cons a t) (Fin.cons_injective_iff.2 ⟨ha, ht⟩)
      refine ⟨_, funext fun i => ?_, drop g hP⟩
      show g.index i.succ = _
      rw [hg]
      exact congrArg some (Fin.cons_succ (α := fun _ => Fin n) a t i)
  intro m
  induction m with
  | zero =>
    intro p
    obtain ⟨f, hf, hP⟩ := inj n 0 (zero_add n) Fin.elim0 fun i => i.elim0
    exact ⟨f, funext fun i => i.elim0, hP⟩
  | succ m ih =>
    intro p
    by_cases htot : ∀ i, ∃ j, p i = some j
    swap
    · -- a dropped source
      obtain ⟨a, ha⟩ : ∃ a, p a = none := by
        obtain ⟨a, ha⟩ := not_forall.1 htot
        exact ⟨a, Option.eq_none_iff_forall_not_mem.2 fun j hj => ha ⟨j, hj⟩⟩
      obtain ⟨g, hg, hP⟩ := ih (p ∘ a.succAbove)
      refine ⟨_, funext fun i => ?_, inert _ (isInert_succAbove a) g hP⟩
      show (finSuccEquiv' a i).bind g.index = p i
      rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
      · rw [finSuccEquiv'_at, ha]
        rfl
      · rw [finSuccEquiv'_succAbove, hg]
        rfl
    choose t ht using htot
    obtain rfl : p = fun i => some (t i) := funext ht
    by_cases hinj : Function.Injective t
    · have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      exact inj (n - (m + 1)) _ (by omega) t hinj
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, t i = t j ∧ i ≠ j := by
      simpa [Function.Injective] using hinj
    cases m with
    | zero => exact absurd (Subsingleton.elim (α := Fin 1) i j) hne
    | succ r =>
      let τ₀ : Equiv.Perm (Fin (r + 2)) := Equiv.swap 0 i
      let τ : Equiv.Perm (Fin (r + 2)) := (Equiv.swap 1 (τ₀ j)).trans τ₀
      have h0 : τ₀ j ≠ 0 := fun e => hne (τ₀.injective ((Equiv.swap_apply_right 0 i).trans e.symm))
      have hτ0 : τ 0 = i := by
        show τ₀ (Equiv.swap 1 (τ₀ j) 0) = i
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) h0.symm]
        exact Equiv.swap_apply_left 0 i
      have hτ1 : τ 1 = j := by
        show τ₀ (Equiv.swap 1 (τ₀ j) 1) = j
        rw [Equiv.swap_apply_left]
        exact Equiv.swap_apply_self 0 i j
      obtain ⟨g, hg, hP⟩ := ih fun l => some (t (τ l.succ))
      refine ⟨_, funext fun a => ?_, inert _ (isInert_equiv τ.symm) _ (pair g hP)⟩
      obtain ⟨b, rfl⟩ := τ.surjective a
      show g.index ((DiscConfiguration.pair r).target (τ.symm (τ b))) = some (t (τ b))
      rw [τ.symm_apply_apply, hg]
      refine Fin.cases ?_ (fun c => ?_) b
      · show some (t (τ 1)) = some (t (τ 0))
        rw [hτ1, hτ0, hij]
      · rfl

end Mor

end FactorizationHomology.Bridge.HalfPlane

end
