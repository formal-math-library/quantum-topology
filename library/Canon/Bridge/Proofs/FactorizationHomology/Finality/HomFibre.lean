import Canon.Bridge.Proofs.FactorizationHomology.Finality.ConePaths
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.CubeSpaceFamily

/-!
# The fibres of slices of a coherent nerve, in every universe

For a simplicial category with mapping objects in any universe the simplices of the slice over a
vertex `y` which forget to a vertex `x` are the maps from the cubes of chains to the mapping
object from `x` to `y`, by their values on the paths to the last vertex.

## Main definitions

* `SSet.coneSlice.point`, `SSet.coneSlice.leg`, `SSet.coneSlice.landing`
* `SSet.coneSlice.fibreIso`

## Main results

* `SSet.coneSlice.landing_preimage_vertexFibre`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CategoryTheory.SimplicialNerve.HornFilling (pt mkChain le_of_chain le_of_mem chain_mono
  concat chain_self_eq segment contains_left)
open Canon.coherentNerve (Chain cube cubeSpace cubePart)

universe w v

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m m' L L' : SimplexCategoryᵒᵖ}

/-- The object at a vertex. -/
abbrev point (y : (SimplicialNerve C) _⦋0⦌) : C :=
  y.obj (pt.{v} (0 : Fin 1))

/-- The value of a simplex on a chain of paths. -/
abbrev value (σ : (SimplicialNerve C).obj m) {a b : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    (SimplicialCategory.sHom (σ.obj (pt a)) (σ.obj (pt b))).obj L :=
  (σ.map (pt a) (pt b)).app L p

theorem value_self (σ : (SimplicialNerve C).obj m) {a : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a a L) :
    value σ p = sId (σ.obj (pt a)) L := by
  refine Eq.trans ?_ (map_app_id σ (⟨a⟩ : ULift.{v} (Fin (m.unop.len + 1))) L)
  refine congrArg ((σ.map (pt a) (pt a)).app L) ((chain_self_eq p).trans ?_)
  exact (chain_self_eq _).symm

theorem value_concat (σ : (SimplicialNerve C).obj m) {a b c : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L)
    (q : SimplicialNerve.HornFilling.Chain.{v} b c L) :
    value σ (concat p q) = sComp (value σ p) (value σ q) :=
  map_app_comp σ p q

/-- A simplex as one between equal objects. -/
def castHom {A A' B B' : C} (eA : A = A') (eB : B = B')
    (f : (SimplicialCategory.sHom A B).obj L) : (SimplicialCategory.sHom A' B').obj L :=
  eA ▸ eB ▸ f

theorem castHom_heq {A A' B B' : C} (eA : A = A') (eB : B = B')
    (f : (SimplicialCategory.sHom A B).obj L) : castHom eA eB f ≍ f := by
  subst eA eB
  rfl

theorem map_castHom {A A' B B' : C} (eA : A = A') (eB : B = B') (u : L ⟶ L')
    (f : (SimplicialCategory.sHom A B).obj L) :
    (SimplicialCategory.sHom A' B').map u (castHom eA eB f) =
      castHom eA eB ((SimplicialCategory.sHom A B).map u f) := by
  subst eA eB
  rfl

theorem sId_heq {A A' : C} (e : A = A') : sId A L ≍ sId A' L := by
  subst e
  rfl

theorem sComp_sId_heq {A B E A₀ : C} (eA : A = A₀) (eB : B = A₀)
    {f : (SimplicialCategory.sHom A B).obj L} (hf : f ≍ sId A₀ L)
    (g : (SimplicialCategory.sHom B E).obj L) : sComp f g ≍ g := by
  subst eA eB
  obtain rfl := eq_of_heq hf
  exact heq_of_eq (sId_comp g)

/-- Simplices of a coherent nerve with equal objects and equal values are equal. -/
theorem simplex_ext {σ τ : (SimplicialNerve C).obj m}
    (ho : ∀ a : Fin (m.unop.len + 1), σ.obj (pt a) = τ.obj (pt a))
    (hm : ∀ (a b : Fin (m.unop.len + 1)) L (p : SimplicialNerve.HornFilling.Chain.{v} a b L),
      value σ p ≍ value τ p) : σ = τ := by
  obtain ⟨o, f, _, _⟩ := σ
  obtain ⟨o', f', _, _⟩ := τ
  obtain rfl : o = o' := funext fun x ↦ ho x.as.down
  obtain rfl : f = f' := funext fun x ↦ funext fun y ↦ NatTrans.ext (funext fun L ↦
    ConcreteCategory.hom_ext _ _ fun p ↦ eq_of_heq (hm x.as.down y.as.down L p))
  rfl

theorem vertex_ext {σ τ : (SimplicialNerve C) _⦋0⦌} (h : point σ = point τ) : σ = τ := by
  refine simplex_ext (m := op ⦋0⦌) (fun a ↦ ?_) fun a b L p ↦ ?_
  · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h
  · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ((heq_of_eq (value_self σ p)).trans (sId_heq h)).trans (heq_of_eq (value_self τ p).symm)

variable {y x : (SimplicialNerve C) _⦋0⦌}

theorem last_obj (σ : (overVertex y).obj m) :
    σ.1.obj (pt.{v} (Fin.last (m.unop.len + 1))) = point y :=
  congrArg point σ.2

/-- The value of a simplex of the slice on a chain of paths to the last vertex, as a simplex of
the mapping object to the vertex. -/
def leg (σ : (overVertex y).obj m) {a : Fin (m.unop.len + 1 + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a (Fin.last (m.unop.len + 1)) L) :
    (SimplicialCategory.sHom (σ.1.obj (pt a)) (point y)).obj L :=
  castHom rfl (last_obj σ) (value σ.1 p)

theorem leg_heq (σ : (overVertex y).obj m) {a : Fin (m.unop.len + 1 + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a (Fin.last (m.unop.len + 1)) L) :
    leg σ p ≍ value σ.1 p :=
  castHom_heq _ _ _

theorem mem_of_heq {P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex} {A A' : C}
    (e : A = A') {f : (SimplicialCategory.sHom A (point y)).obj L}
    {f' : (SimplicialCategory.sHom A' (point y)).obj L} (hf : f ≍ f') :
    f ∈ (P A).obj L ↔ f' ∈ (P A').obj L := by
  subst e
  obtain rfl := eq_of_heq hf
  rfl

/-- The values to the last vertex of a face of a simplex of the slice lie in a part once those of
the simplex at the corresponding vertex do. -/
theorem leg_map_mem {P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex}
    (g : m ⟶ m') {σ : (overVertex y).obj m} (a : Fin (m'.unop.len + 1))
    (hσ : ∀ p : SimplicialNerve.HornFilling.Chain.{v} (g.unop.toOrderHom a).castSucc
      (Fin.last (m.unop.len + 1)) L, leg σ p ∈ (P _).obj L)
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m'.unop.len + 1)) L) :
    leg ((overVertex y).map g σ) p ∈ (P _).obj L := by
  let φ := (overVertex.extendLast g.unop).toOrderHom
  let F := SimplicialThickening.functor φ.uliftMap
  let p₁ : SimplicialNerve.HornFilling.Chain.{v} (φ a.castSucc) (φ (Fin.last _)) L :=
    (F.map (pt a.castSucc) (pt (Fin.last _))).app L p
  have hheq : leg ((overVertex y).map g σ) p ≍ value σ.1 p₁ := castHom_heq _ _ _
  have key : ∀ {b b' : Fin (m.unop.len + 1 + 1)} (_ : b = (g.unop.toOrderHom a).castSucc)
      (_ : b' = Fin.last _) (q : SimplicialNerve.HornFilling.Chain.{v} b b' L)
      (f : (SimplicialCategory.sHom (σ.1.obj (pt b)) (point y)).obj L), f ≍ value σ.1 q →
      f ∈ (P _).obj L := by
    intro b b' hb hb' q f hf
    subst hb hb'
    exact (mem_of_heq rfl (hf.trans (leg_heq σ q).symm)).2 (hσ q)
  exact key (overVertex.extendLast_castSucc g.unop a) (overVertex.extendLast_last g.unop) p₁
    _ hheq

/-- The simplices of the slice with values to the last vertex in given parts of the mapping
objects. -/
def landing (P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex) :
    (overVertex y).Subcomplex where
  obj m := {σ | ∀ (a : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L),
    leg σ p ∈ (P _).obj L}
  map g _ hσ a _ p := leg_map_mem g a (hσ _ _) p

theorem landing_mono {P P' : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex}
    (h : ∀ A, P A ≤ P' A) : landing P ≤ landing P' :=
  fun _ _ hσ a L p ↦ h _ L (hσ a L p)

theorem mem_vertexFibre_iff (σ : (overVertex y).obj m) :
    σ ∈ (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x)).obj m ↔
      (overVertex.forget y).app m σ =
        (SimplicialNerve C).map (SimplexCategory.const m.unop ⦋0⦌ 0).op x := by
  have h : ∀ z : (Δ[0] : SSet.{max w v}).obj m, (yonedaEquiv.symm x).app m z =
      (SimplicialNerve C).map (SimplexCategory.const m.unop ⦋0⦌ 0).op x := fun z ↦ by
    rw [eq_of_stdSimplex_zero z (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))]
    exact yonedaEquiv_symm_app_objEquiv_symm x _
  exact ⟨fun ⟨z, hz⟩ ↦ hz.symm.trans (h z),
    fun hσ ↦ ⟨stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0), (h _).trans hσ.symm⟩⟩

section Value

variable {σ : (overVertex y).obj m}
  (hσ : σ ∈ (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x)).obj m)

include hσ

theorem fibre_obj (a : Fin (m.unop.len + 1)) : σ.1.obj (pt a.castSucc) = point x :=
  congrArg (fun s : (SimplicialNerve C).obj m ↦ s.obj (pt a)) ((mem_vertexFibre_iff σ).1 hσ)

/-- A simplex of the fibre takes identities on the paths avoiding the last vertex. -/
theorem value_heq_sId {a b : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc b.castSucc L) :
    value σ.1 p ≍ sId (point x) L := by
  let q : SimplicialNerve.HornFilling.Chain.{v} a b L := mkChain (fun k ↦
    { I := {c | (⟨c.down.castSucc⟩ : ULift.{v} _) ∈ (p.obj k).I}
      left := (p.obj k).left
      right := (p.obj k).right
      left_le := fun c hc ↦ ULift.down_le.1
        (Fin.castSucc_le_castSucc_iff.1 (le_of_mem p hc).1)
      le_right := fun c hc ↦ ULift.down_le.1
        (Fin.castSucc_le_castSucc_iff.1 (le_of_mem p hc).2) })
    fun _ _ h _ hc ↦ chain_mono p h hc
  let φ := (overVertex.initialFace m.unop).toOrderHom
  let q₁ : SimplicialNerve.HornFilling.Chain.{v} a.castSucc b.castSucc L :=
    ((SimplicialThickening.functor φ.uliftMap).map (pt a) (pt b)).app L q
  have hq : q₁ = p := SimplicialNerve.HornFilling.chain_ext fun k ↦ Set.ext fun c ↦ by
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨c', hc', rfl⟩
      exact hc'
    · obtain ⟨c', e⟩ := Fin.exists_castSucc_eq.2
        ((le_of_mem p hc).2.trans_lt (Fin.castSucc_lt_last b)).ne
      obtain rfl : (⟨c'.castSucc⟩ : ULift.{v} _) = c := ULift.ext _ _ e
      exact ⟨⟨c'⟩, hc, rfl⟩
  rw [← hq]
  have key : ∀ {τ : (SimplicialNerve C).obj m}, (overVertex.forget y).app m σ = τ →
      value σ.1 q₁ ≍ value τ q := by
    rintro τ rfl
    rfl
  refine (key ((mem_vertexFibre_iff σ).1 hσ)).trans ?_
  exact heq_of_eq (value_self x (((SimplicialThickening.functor
    (SimplexCategory.const m.unop ⦋0⦌ 0).toOrderHom.uliftMap).map (pt a) (pt b)).app L q))

theorem value_concat_heq {a b : Fin (m.unop.len + 1)} {c : Fin (m.unop.len + 1 + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc b.castSucc L)
    (q : SimplicialNerve.HornFilling.Chain.{v} b.castSucc c L) :
    value σ.1 (concat p q) ≍ value σ.1 q :=
  (heq_of_eq (value_concat σ.1 p q)).trans
    (sComp_sId_heq (fibre_obj hσ a) (fibre_obj hσ b) (value_heq_sId hσ p) _)

/-- The value of a simplex of the fibre on a chain of sets. -/
def chainValue (T : Chain.{max w v} m.unop L) :
    (SimplicialCategory.sHom (point x) (point y)).obj L :=
  castHom (fibre_obj hσ _) (last_obj σ) (value σ.1 (pathOf T))

theorem value_heq_chainValue {a : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L) :
    value σ.1 p ≍ chainValue hσ (chainOf p) := by
  let T := chainOf.{max w v} p
  have hmem : ∀ k, ∀ c ∈ pathSets p k, (⟨c.castSucc⟩ : ULift.{v} _) ∈ (p.obj k).I :=
    fun k c hc ↦ by
    rcases mem_pathSets.1 hc with rfl | h
    · rw [Fin.lastCases_castSucc]
      exact (p.obj k).left
    · exact h
  have htop : SimplicialNerve.HornFilling.Contains (T.top 0).castSucc p := fun k ↦
    chain_mono p (Fin.zero_le k) (hmem 0 _ (Finset.mem_filter.1 (T.top_mem 0)).1)
  let P := segment p a.castSucc (T.top 0).castSucc (le_of_mem p (htop 0)).1 (contains_left p) htop
  have hp : p = concat P (pathOf T) :=
      SimplicialNerve.HornFilling.chain_ext fun k ↦ Set.ext fun c ↦ by
    refine ⟨fun hc ↦ ?_, ?_⟩
    · by_cases hc' : c.down ≤ (T.top 0).castSucc
      · exact Or.inl ⟨hc, (le_of_mem p hc).1, hc'⟩
      · refine Or.inr ?_
        by_cases hl : c.down = Fin.last _
        · exact Or.inl hl
        · obtain ⟨b, e⟩ := Fin.exists_castSucc_eq.2 hl
          refine Or.inr ⟨b, Finset.mem_filter.2 ⟨mem_pathSets.2 (Or.inr (e ▸ hc)), ?_⟩, e⟩
          exact (Chain.top_ofSets _ _ _ 0).ge.trans
            (Fin.castSucc_le_castSucc_iff.1 (e ▸ le_of_not_ge hc'))
    · rintro (h | h | ⟨b, hb, e⟩)
      · exact h.1
      · exact (ULift.ext _ _ h : c = ⟨Fin.last _⟩) ▸ (p.obj k).right
      · exact (ULift.ext _ _ e : (⟨b.castSucc⟩ : ULift.{v} _) = c) ▸
          hmem k b (Finset.mem_filter.1 hb).1
  refine (heq_of_eq (congrArg (value σ.1) hp)).trans ?_
  exact (value_concat_heq hσ P (pathOf T)).trans (castHom_heq _ _ _).symm

theorem map_chainValue (g : L ⟶ L') (T : Chain.{max w v} m.unop L) :
    (SimplicialCategory.sHom (point x) (point y)).map g (chainValue hσ T) =
      chainValue hσ (T.restrict g) := by
  unfold chainValue
  refine (map_castHom _ _ g _).trans (eq_of_heq ((castHom_heq _ _ _).trans ?_))
  refine (heq_of_eq (NatTrans.naturality_apply
    (σ.1.map (pt (T.top 0).castSucc) (pt (Fin.last _))) g (pathOf T)).symm).trans ?_
  refine (value_heq_chainValue hσ _).trans (heq_of_eq (congrArg (chainValue hσ) ?_))
  exact (chainOf_map g (pathOf T)).trans (by rw [chainOf_pathOf])

end Value

theorem chainValue_map {σ : (overVertex y).obj m}
    (hσ : σ ∈ (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x)).obj m) (g : m ⟶ m')
    (T : Chain.{max w v} m'.unop L) :
    chainValue ((vertexFibre (overVertex.forget y) (yonedaEquiv.symm x)).map g hσ) T =
      chainValue hσ (T.image g.unop) := by
  refine eq_of_heq (((castHom_heq _ _ _).trans ?_).trans (castHom_heq _ _ _).symm)
  let φ := (overVertex.extendLast g.unop).toOrderHom
  let p₁ : SimplicialNerve.HornFilling.Chain.{v} (φ (T.top 0).castSucc) (φ (Fin.last _)) L :=
    ((SimplicialThickening.functor φ.uliftMap).map (pt _) (pt _)).app L (pathOf T)
  show value σ.1 p₁ ≍ _
  have key : ∀ {b b' c c' : Fin (m.unop.len + 1 + 1)} (_ : b = c) (_ : b' = c')
      (p : SimplicialNerve.HornFilling.Chain.{v} b b' L)
      (q : SimplicialNerve.HornFilling.Chain.{v} c c' L),
      (∀ k, (p.obj k).I = (q.obj k).I) → value σ.1 p ≍ value σ.1 q := by
    intro b b' c c' hb hb' p q h
    subst hb hb'
    rw [SimplicialNerve.HornFilling.chain_ext h]
  refine key ((overVertex.extendLast_castSucc g.unop _).trans
    (congrArg Fin.castSucc (T.top_image g.unop 0).symm))
    (overVertex.extendLast_last g.unop) _ _ fun k ↦ Set.ext fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨b, hb | ⟨b', hb', e⟩, rfl⟩
    · refine Or.inl ?_
      show (overVertex.extendLast g.unop).toOrderHom b.down = _
      rw [hb]
      exact overVertex.extendLast_last g.unop
    · refine Or.inr ⟨g.unop.toOrderHom b', Finset.mem_image_of_mem _ hb', ?_⟩
      show _ = (overVertex.extendLast g.unop).toOrderHom b.down
      rw [← e]
      exact (overVertex.extendLast_castSucc g.unop b').symm
  · rintro (hc | ⟨b, hb, e⟩)
    · exact ⟨⟨Fin.last _⟩, Or.inl rfl,
        ULift.ext _ _ ((overVertex.extendLast_last g.unop).trans hc.symm)⟩
    · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      exact ⟨⟨b'.castSucc⟩, Or.inr ⟨b', hb', rfl⟩,
        ULift.ext _ _ ((overVertex.extendLast_castSucc g.unop b').trans e)⟩

/-- The space of maps between the objects of two vertices, in the universe of the nerve. -/
abbrev homSpace (x y : (SimplicialNerve C) _⦋0⦌) : SSet.{max w v} :=
  uliftFunctor.{w, v}.obj (SimplicialCategory.sHom (point x) (point y))

/-- The map of chains of a simplex of the fibre. -/
def valueMap (σ : (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x) : SSet.{max w v}).obj m) :
    cube.obj m.unop ⟶ homSpace x y where
  app l := ↾fun (T : Chain.{max w v} m.unop l) ↦ ULift.up (chainValue σ.2 T)
  naturality _ _ g := by
    refine ConcreteCategory.hom_ext _ _ fun T ↦ ?_
    exact congrArg ULift.up (map_chainValue σ.2 g T).symm

/-- Which end a vertex of the cone is on. -/
def endOf {n : ℕ} (i : Fin (n + 1)) : Fin 2 :=
  if i = Fin.last n then 1 else 0

theorem endOf_mono {n : ℕ} : Monotone (endOf (n := n)) := fun i j h ↦ by
  dsimp only [endOf]
  split_ifs with hi hj
  · exact le_rfl
  · exact absurd (le_antisymm (Fin.le_last j) (hi ▸ h)) hj
  · exact Fin.zero_le _
  · exact le_rfl

theorem endOf_castSucc {n : ℕ} (i : Fin (n + 1)) : endOf i.castSucc = 0 :=
  if_neg (Fin.castSucc_lt_last i).ne

theorem endOf_last (n : ℕ) : endOf (Fin.last n) = 1 :=
  if_pos rfl

/-- The two ends, by position. -/
def ends (A B : C) : Fin 2 → C :=
  Fin.cons A (Fin.cons B finZeroElim)

/-- The maps between the ends given by one simplex of maps. -/
def endsHom {A B : C} (ψ : (SimplicialCategory.sHom A B).obj L) :
    ∀ a b : Fin 2, a ≤ b → (SimplicialCategory.sHom (ends A B a) (ends A B b)).obj L :=
  Fin.cons (Fin.cons (fun _ ↦ sId A L) (Fin.cons (fun _ ↦ ψ) finZeroElim))
    (Fin.cons (Fin.cons (fun h ↦ absurd h (show ¬ (1 : Fin 2) ≤ 0 by decide))
      (Fin.cons (fun _ ↦ sId B L) finZeroElim)) finZeroElim)

theorem endsHom_map {A B : C} (g : L ⟶ L') (ψ : (SimplicialCategory.sHom A B).obj L)
    (a b : Fin 2) (h : a ≤ b) :
    (SimplicialCategory.sHom (ends A B a) (ends A B b)).map g (endsHom ψ a b h) =
      endsHom ((SimplicialCategory.sHom A B).map g ψ) a b h := by
  fin_cases a <;> fin_cases b
  · exact (NatTrans.naturality_apply (eId SSet.{v} A) g PUnit.unit).symm
  · rfl
  · exact absurd h (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact (NatTrans.naturality_apply (eId SSet.{v} B) g PUnit.unit).symm

theorem endsHom_self {A B : C} (ψ : (SimplicialCategory.sHom A B).obj L) (a : Fin 2)
    (h : a ≤ a) : endsHom ψ a a h = sId (ends A B a) L := by
  fin_cases a <;> rfl

theorem endsHom_heq_of_eq {A B : C} {f : (SimplicialCategory.sHom A B).obj L} {a b : Fin 2}
    (ha : a = 0) (hb : b = 1) (h : a ≤ b) : endsHom f a b h ≍ f := by
  subst ha hb
  rfl

theorem endsHom_heq_sId {A B : C} (f : (SimplicialCategory.sHom A B).obj L) {a b : Fin 2}
    (ha : a = 0) (hb : b = 0) (h : a ≤ b) : endsHom f a b h ≍ sId A L := by
  subst ha hb
  rfl

theorem endsHom_comp {A B : C} {f f' f'' : (SimplicialCategory.sHom A B).obj L} {a b c : Fin 2}
    (hab : a ≤ b) (hbc : b ≤ c) (h₀ : b = 0 → c = 1 → f'' = f') (h₁ : b = 1 → f'' = f) :
    endsHom f'' a c (hab.trans hbc) = sComp (endsHom f a b hab) (endsHom f' b c hbc) := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact (sId_comp _).symm
  · exact (h₀ rfl rfl).trans (sId_comp _).symm
  · exact absurd hbc (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact (h₁ rfl).trans (sComp_id _).symm
  · exact absurd hab (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact absurd hab (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact absurd hbc (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact (sId_comp _).symm

/-- The diagram of a map of chains. -/
def ofCubeDiagram (h : cube.obj m.unop ⟶ homSpace x y) :
    Diagram fun a : ULift.{v} (Fin (m.unop.len + 1 + 1)) ↦
      ends (point x) (point y) (endOf a.down) where
  app a b L p := endsHom (ULift.down (h.app L (chainOf (a := a.down) (b := b.down) p)))
    (endOf a.down) (endOf b.down) (endOf_mono (le_of_chain (x := a.down) (y := b.down) p))
  app_map a b L L' g p := by
    refine Eq.trans ?_ (endsHom_map g _ _ _ _).symm
    refine congrArg (fun f ↦ endsHom f _ _ _) ?_
    refine (congrArg (fun T ↦ ULift.down (h.app L' T)) (chainOf_map g p)).trans ?_
    exact congrArg ULift.down (NatTrans.naturality_apply h g (chainOf p))
  app_id a L := endsHom_self _ _ _
  app_comp a b c L p q := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    refine endsHom_comp (endOf_mono (le_of_chain p)) (endOf_mono (le_of_chain q))
      (fun hb _ ↦ ?_) fun hb ↦ ?_
    · induction b using Fin.lastCases with
      | last => exact absurd (hb.symm.trans (endOf_last _)) (by decide)
      | cast b => exact congrArg (fun T ↦ ULift.down (h.app L T)) (chainOf_concat_castSucc p q)
    · induction b using Fin.lastCases with
      | last => exact congrArg (fun T ↦ ULift.down (h.app L T)) (chainOf_concat_last p q)
      | cast b => exact absurd ((endOf_castSucc b).symm.trans hb) (by decide)

/-- The simplex of a map of chains, in the slice. -/
def ofCube (h : cube.obj m.unop ⟶ homSpace x y) : (overVertex y).obj m :=
  ⟨(ofCubeDiagram h).toFunctor, vertex_ext <| by
    show ends (point x) (point y) (endOf (Fin.last _)) = _
    rw [endOf_last]
    rfl⟩

theorem ofCube_obj (h : cube.obj m.unop ⟶ homSpace x y) (a : Fin (m.unop.len + 1)) :
    (ofCube h).1.obj (pt a.castSucc) = point x := by
  show ends (point x) (point y) (endOf a.castSucc) = _
  rw [endOf_castSucc]
  rfl

theorem ofCube_mem (h : cube.obj m.unop ⟶ homSpace x y) :
    ofCube h ∈ (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x)).obj m := by
  refine (mem_vertexFibre_iff _).2 (simplex_ext (fun a ↦ ofCube_obj h a) fun a b L p ↦ ?_)
  refine HEq.trans (b := sId (point x) L) ?_ (heq_of_eq (value_self x _).symm)
  exact endsHom_heq_sId _ (endOf_castSucc a) (endOf_castSucc b) _

theorem ofCube_valueMap
    (σ : (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x) : SSet.{max w v}).obj m) :
    ofCube (valueMap σ) = σ.1 := by
  refine Subtype.ext ?_
  have ho : ∀ a : Fin (m.unop.len + 1 + 1),
      (ofCube (valueMap σ)).1.obj (pt a) = σ.1.1.obj (pt a) := fun a ↦ by
    induction a using Fin.lastCases with
    | last => exact (last_obj (ofCube (valueMap σ))).trans (last_obj σ.1).symm
    | cast a => exact (ofCube_obj _ a).trans (fibre_obj σ.2 a).symm
  refine simplex_ext (m := op ⦋m.unop.len + 1⦌) ho fun a b L p ↦ ?_
  induction b using Fin.lastCases with
  | last =>
    induction a using Fin.lastCases with
    | last =>
      exact ((heq_of_eq (value_self _ p)).trans (sId_heq (ho _))).trans
        (heq_of_eq (value_self _ p).symm)
    | cast a =>
      exact (endsHom_heq_of_eq (endOf_castSucc a) (endOf_last _) _).trans
        (value_heq_chainValue σ.2 p).symm
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
    | cast a =>
      exact (endsHom_heq_sId _ (endOf_castSucc a) (endOf_castSucc b) _).trans
        (value_heq_sId σ.2 p).symm

theorem valueMap_ofCube (h : cube.obj m.unop ⟶ homSpace x y) :
    valueMap (⟨ofCube h, ofCube_mem h⟩ :
      (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x) : SSet.{max w v}).obj m) = h := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun T ↦ ?_
  refine ULift.ext _ _ (eq_of_heq ((castHom_heq _ _ _).trans ?_))
  refine (endsHom_heq_of_eq (endOf_castSucc _) (endOf_last _) _).trans (heq_of_eq ?_)
  exact congrArg (fun T ↦ ULift.down (h.app L T)) (chainOf_pathOf T)

/-- The fibre of the slice is the cube space of the space of maps. -/
def fibreIso (x y : (SimplicialNerve C) _⦋0⦌) :
    (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x) : SSet.{max w v}) ≅
      cubeSpace (homSpace x y) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := valueMap
      invFun := fun h ↦ ⟨ofCube h, ofCube_mem h⟩
      left_inv := fun σ ↦ Subtype.ext (ofCube_valueMap σ)
      right_inv := valueMap_ofCube })
    fun g ↦ by
      refine ConcreteCategory.hom_ext _ _ fun σ ↦ SSet.hom_ext fun l ↦ ?_
      refine ConcreteCategory.hom_ext _ _ fun T ↦ ?_
      exact congrArg ULift.up (chainValue_map σ.2 g T)

/-- A part in the universe of the nerve. -/
def upPart {K : SSet.{v}} (A : K.Subcomplex) : (uliftFunctor.{w, v}.obj K).Subcomplex where
  obj m := {z | z.down ∈ A.obj m}
  map g _ hz := A.map g hz

/-- On the fibre, landing in parts is having the values on chains in the part at its object. -/
theorem landing_preimage_vertexFibre
    (P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex) :
    (landing P).preimage (vertexFibre (overVertex.forget y) (yonedaEquiv.symm x)).ι =
      (cubePart (upPart.{w} (P (point x)))).preimage (fibreIso x y).hom := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun σ ↦ ⟨fun h L T ↦ ?_, fun h a L p ↦ ?_⟩)
  · exact (mem_of_heq (fibre_obj σ.2 _) ((leg_heq σ.1 _).trans (castHom_heq _ _ _).symm)).1
      (h (Chain.top T 0) L (pathOf T))
  · exact (mem_of_heq (fibre_obj σ.2 a)
      ((leg_heq σ.1 p).trans (value_heq_chainValue σ.2 p))).2 (h L (chainOf p))

end SSet.coneSlice
