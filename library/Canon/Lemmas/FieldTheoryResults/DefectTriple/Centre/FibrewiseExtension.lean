/-
Maps on a fibred category from maps on the fibres.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StairExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Fibrewise extension over a fibred category

Let `P : J ⥤ B` be fibred and `τ : J ⥤ D`.  Maps over `τ` on the fibres and on the chains in some
classes extend to the nerve of `J`, skeleton by skeleton of the nerve of `B`, when pushing along
cartesian arrows gives maps that fill to the given maps on the fibres.

## Main results

* `FieldTheoryResults.DefectTriple.exists_fibrewise_extension`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {D J B : Type u} [Category.{0} D] [Category.{0} J] [Category.{0} B] {V : SSet.{u}}
  {q : V ⟶ nerve D} {P : J ⥤ B} {τ : J ⥤ D} {ι : Type w} {A : ι → J → Prop}

variable (P A) in
/-- The chains in some `A` and those over the skeleton below `k`. -/
def skeletalPart (k : ℕ) : (nerve J).Subcomplex :=
  chainsInSome A ⊔ ((nerve B).skeleton k).preimage (nerveMap P)

/-- A path in a chain as a morphism of simplices. -/
def placeMap {d : SimplexCategoryᵒᵖ} {n : ℕ} (θ : ComposableArrows (Fin (n + 1)) d.unop.len) :
    d.unop ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨θ.obj, fun _ _ h => leOfHom (θ.map (homOfLE h))⟩

/-- A path is the functor of its morphism of simplices. -/
theorem comp_eq_map_placeMap {d : SimplexCategoryᵒᵖ} {n : ℕ} (σ : ComposableArrows B n)
    (θ : ComposableArrows (Fin (n + 1)) d.unop.len) :
    θ ⋙ σ = (nerve B).map (placeMap θ).op σ := by
  refine congrArg (· ⋙ σ) ?_
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- The skeletal part contains the chains that miss a place. -/
theorem containsMissing_skeletalPart {m : ℕ} (σ : ComposableArrows B (m + 1)) :
    ContainsMissing (P := P) (skeletalPart P A (m + 1)) σ := fun d x θ h j hj => by
  obtain ⟨i, f', hf⟩ := SimplexCategory.eq_comp_δ_of_not_surjective (placeMap θ) fun hs => by
    obtain ⟨l, hl⟩ := hs j
    exact hj l hl
  refine Or.inr ?_
  change (x ⋙ P : ComposableArrows B d.unop.len) ∈ ((nerve B).skeleton (m + 1)).obj d
  rw [h, comp_eq_map_placeMap, hf, op_comp]
  erw [Functor.map_comp_apply]
  exact ((nerve B).skeleton (m + 1)).map _ ((nerve B).mem_skeleton _ (Nat.lt_succ_self m))

/-- A simplex of the nerve, as a chain. -/
abbrev chainOf {n : ℕ} (σ : (nerve B).nonDegenerate n) : ComposableArrows B n :=
  σ.1

/-- The first skeletal part: the classes and the fibres. -/
theorem exists_skeletalMap_one {R fA F Q} (hd : IsFillable q P τ A R fA F Q) :
    ∃ G : (skeletalPart P A 1 : SSet.{u}) ⟶ V,
      G ≫ q = (skeletalPart P A 1).ι ≫ nerveMap τ ∧
      (∀ d x hx hx', G.app d ⟨x, hx'⟩ = fA.app d ⟨x, hx⟩) ∧
      ∀ S d (x : (nerve (P.Fiber S)).obj d)
        (hx : (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ (skeletalPart P A 1).obj d),
        G.app d ⟨_, hx⟩ = (F S).app d x := by
  let φ : ∀ S : B, nerve (P.Fiber S) ⟶ nerve J := fun S =>
    nerveMap Functor.Fiber.fiberInclusion
  obtain ⟨G, hGA, hGF, hGq⟩ := exists_glue_family (chainsInSome A) φ fA F q (nerveMap τ)
    hd.fA_comp (fun S => hd.F_comp S) (fun S d x hx => (hd.F_eq S d x hx).symm)
    (fun S S' d x x' _ e => by
      have e₀ : P.obj ((x : ComposableArrows _ d.unop.len).obj 0).1 =
          P.obj ((x' : ComposableArrows _ d.unop.len).obj 0).1 :=
        congrArg P.obj (Functor.congr_obj e 0)
      rw [((x : ComposableArrows _ d.unop.len).obj 0).2,
        ((x' : ComposableArrows _ d.unop.len).obj 0).2] at e₀
      subst e₀
      obtain rfl : x = x' := by
        refine CategoryTheory.Functor.ext
          (fun i => Functor.Fiber.fiberInclusion_obj_inj (Functor.congr_obj e i))
          fun i j f => Functor.Fiber.hom_ext ?_
        refine (Functor.congr_hom e f).trans ?_
        change eqToHom _ ≫ Functor.Fiber.fiberInclusion.map (x'.map f) ≫ eqToHom _ = _
        simp [eqToHom_map]
        rfl
      rfl)
  have hle : skeletalPart P A 1 ≤ chainsInSome A ⊔ ⨆ S, Subcomplex.range (φ S) := by
    refine sup_le_sup le_rfl fun d x hx => ?_
    change (x : ComposableArrows J d.unop.len) ⋙ P ∈ ((nerve B).skeleton 1).obj d at hx
    rw [SSet.skeleton_succ, SSet.skeleton_zero, bot_sup_eq] at hx
    simp only [Subfunctor.iSup_obj] at hx
    obtain ⟨_, ⟨⟨σ, hσ⟩, rfl⟩, hx⟩ := hx
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    obtain ⟨S, rfl⟩ := ComposableArrows.mk₀_surjective σ
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨S, Functor.Fiber.inducedFunctor (F := (x : ComposableArrows J d.unop.len))
      (hf.symm.trans (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        ((Category.id_comp _).trans (Category.id_comp _)).symm)), rfl⟩
  refine ⟨Subcomplex.homOfLE hle ≫ G, ?_, fun d x hx hx' => ?_, fun S d x hx => ?_⟩
  · rw [Category.assoc, hGq]; rfl
  · exact congrArg (fun φ => φ.app d ⟨x, hx⟩) hGA
  · exact congrArg (fun φ => φ.app d x) (hGF S)

variable [P.IsFibered]

/-- The step from one skeletal part to the next. -/
theorem exists_skeletalMap_succ (hq : IsCoCartesianFibration q) {R fA F Q}
    (hd : IsFillable q P τ A R fA F Q) (m : ℕ) (G : (skeletalPart P A (m + 1) : SSet.{u}) ⟶ V)
    (hGq : G ≫ q = (skeletalPart P A (m + 1)).ι ≫ nerveMap τ)
    (hGA : ∀ d x hx hx', G.app d ⟨x, hx'⟩ = fA.app d ⟨x, hx⟩)
    (hGF : ∀ S d (x : (nerve (P.Fiber S)).obj d)
      (hx : (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ (skeletalPart P A (m + 1)).obj d),
      G.app d ⟨_, hx⟩ = (F S).app d x) :
    ∃ G' : (skeletalPart P A (m + 2) : SSet.{u}) ⟶ V,
      G' ≫ q = (skeletalPart P A (m + 2)).ι ≫ nerveMap τ ∧
      ∀ d x hx hx', G'.app d ⟨x, hx'⟩ = G.app d ⟨x, hx⟩ := by
  let T := skeletalPart P A (m + 1)
  have hAT : chainsInSome A ≤ T := le_sup_left
  have hH := fun σ : (nerve B).nonDegenerate (m + 1) =>
    exists_stepMap hq (m := m) σ.1 hd G hGq hAT (by ext d x; exact hGA d x.1 x.2 _) hGF
      (containsMissing_skeletalPart σ.1)
  choose H hHq hH using hH
  -- outside the skeletal part all places occur
  have hepi : ∀ (σ : (nerve B).nonDegenerate (m + 1)) d (s : (nerve (Step P (chainOf σ))).obj d),
      (nerveMap (Step.toJ P (chainOf σ))).app d s ∉ T.obj d →
        ((s : ComposableArrows _ d.unop.len) ⋙ Step.toJ P (chainOf σ)) ⋙ P =
            ((s : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ)) ⋙ σ.1 ∧
          Epi (placeMap ((s : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ))) := by
    intro σ d s hs
    refine ⟨congrArg ((s : ComposableArrows _ d.unop.len) ⋙ ·) (Step.toJ_comp P (chainOf σ)), ?_⟩
    rw [SimplexCategory.epi_iff_surjective]
    intro j
    by_contra hj
    exact hs (containsMissing_skeletalPart σ.1 d _
      ((s : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ))
      (congrArg ((s : ComposableArrows _ d.unop.len) ⋙ ·) (Step.toJ_comp P (chainOf σ))) j
      fun i e => hj ⟨i, e⟩)
  obtain ⟨G', hG', -, hG'q⟩ := exists_glue_family T
    (fun σ : (nerve B).nonDegenerate (m + 1) => nerveMap (Step.toJ P (chainOf σ))) G H q
    (nerveMap τ)
    hGq (fun σ => by rw [hHq]; rfl)
    (fun σ d s hs => by
      refine hH σ d s hs ?_
      rcases hs with ⟨a, ha⟩ | hs'
      · exact Or.inr ⟨a, ha⟩
      refine Or.inl (by_contra fun hne => ?_)
      push Not at hne
      let f := placeMap ((s : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ))
      have : Epi f := by
        rw [SimplexCategory.epi_iff_surjective]
        exact hne
      have hs'' : ((s : ComposableArrows _ d.unop.len) ⋙ Step.toJ P (chainOf σ)) ⋙ P ∈
          ((nerve B).skeleton (m + 1)).obj d := hs'
      rw [show ((s : ComposableArrows _ d.unop.len) ⋙ Step.toJ P (chainOf σ)) ⋙ P =
          (nerve B).map f.op σ.1 from
        (congrArg ((s : ComposableArrows _ d.unop.len) ⋙ ·) (Step.toJ_comp P (chainOf σ))).trans
          (comp_eq_map_placeMap σ.1
            ((s : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ)))] at hs''
      have := isSplitEpi_of_epi f
      have h := ((nerve B).skeleton (m + 1)).map (section_ f).op hs''
      rw [Set.mem_preimage] at h
      erw [← Functor.map_comp_apply] at h
      rw [← op_comp, IsSplitEpi.id, op_id, Functor.map_id_apply] at h
      exact absurd (((nerve B).mem_skeleton_obj_iff_of_nonDegenerate σ _).1 h) (lt_irrefl _))
    (fun σ σ' d s s' hs e => by
      obtain ⟨h₁, hf⟩ := hepi σ d s hs
      obtain ⟨h₂, -⟩ := hepi σ' d s' (fun h => hs (e ▸ h))
      let f := placeMap ((s : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ))
      let f' := placeMap ((s' : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ'))
      have e' : (nerve B).map f.op σ.1 = (nerve B).map f'.op σ'.1 :=
        ((comp_eq_map_placeMap σ.1
            ((s : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ))).symm.trans
          h₁.symm).trans
          ((congrArg (fun y : ComposableArrows J d.unop.len => y ⋙ P) e).trans
            (h₂.trans (comp_eq_map_placeMap σ'.1
            ((s' : ComposableArrows _ d.unop.len) ⋙ Step.toLevel P (chainOf σ')))))
      obtain rfl : σ = σ' := (nerve B).unique_nonDegenerate_simplex _ f σ rfl f' σ' e'
      have hf' : f = f' := (nerve B).unique_nonDegenerate_map _ f σ rfl f' σ e'
      obtain rfl : s = s' := Step.functor_ext e (CategoryTheory.Functor.ext
        (fun i => congrArg (fun g : d.unop ⟶ ⦋m + 1⦌ => g.toOrderHom i) hf')
        fun _ _ _ => Subsingleton.elim _ _)
      rfl)
  have hle : skeletalPart P A (m + 2) ≤ T ⊔ ⨆ σ : (nerve B).nonDegenerate (m + 1),
      Subcomplex.range (nerveMap (Step.toJ P (chainOf σ))) := by
    refine sup_le (le_sup_left.trans le_sup_left) fun d x hx => ?_
    change (x : ComposableArrows J d.unop.len) ⋙ P ∈ ((nerve B).skeleton (m + 2)).obj d at hx
    rw [SSet.skeleton_succ] at hx
    rcases hx with hx | hx
    · exact Or.inl (Or.inr hx)
    refine Or.inr ?_
    simp only [Subfunctor.iSup_obj] at hx
    obtain ⟨_, ⟨σ, rfl⟩, hx⟩ := hx
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    exact ⟨σ, Step.ofChain (x : ComposableArrows J d.unop.len)
      (SimplexCategory.toCat.map f).toFunctor hf.symm, rfl⟩
  refine ⟨Subcomplex.homOfLE hle ≫ G', ?_, fun d x hx hx' => ?_⟩
  · rw [Category.assoc, hG'q]; rfl
  · exact congrArg (fun φ => φ.app d ⟨x, hx⟩) hG'

/-- **Fibrewise extension.**  A fillable datum comes from a map on the nerve of `J`. -/
theorem exists_fibrewise_extension (hq : IsCoCartesianFibration q) {R fA F Q}
    (hd : IsFillable q P τ A R fA F Q) :
    ∃ G : nerve J ⟶ V, G ≫ q = nerveMap τ ∧ (chainsInSome A).ι ≫ G = fA ∧
      ∀ S, nerveMap Functor.Fiber.fiberInclusion ≫ G = F S := by
  let Stage (k : ℕ) := {G : (skeletalPart P A (k + 1) : SSet.{u}) ⟶ V //
    G ≫ q = (skeletalPart P A (k + 1)).ι ≫ nerveMap τ ∧
      (∀ d x hx hx', G.app d ⟨x, hx'⟩ = fA.app d ⟨x, hx⟩) ∧
      ∀ S d (x : (nerve (P.Fiber S)).obj d)
        (hx : (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ (skeletalPart P A (k + 1)).obj d),
        G.app d ⟨_, hx⟩ = (F S).app d x}
  have hmono : ∀ {k l : ℕ}, k ≤ l → skeletalPart P A k ≤ skeletalPart P A l := fun h =>
    sup_le_sup le_rfl fun d x hx => (nerve B).skeleton.monotone h d hx
  -- the fibres lie in every part
  have hfib : ∀ k S d (x : (nerve (P.Fiber S)).obj d),
      (nerveMap Functor.Fiber.fiberInclusion).app d x ∈ (skeletalPart P A (k + 1)).obj d :=
    fun k S d x => Or.inr (by
      change ((x : ComposableArrows _ d.unop.len) ⋙ Functor.Fiber.fiberInclusion) ⋙ P ∈
        ((nerve B).skeleton (k + 1)).obj d
      have h := ((nerve B).skeleton (k + 1)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        ((nerve B).mem_skeleton (ComposableArrows.mk₀ S) (Nat.succ_pos k))
      refine Eq.mp (congrArg (· ∈ ((nerve B).skeleton (k + 1)).obj d) ?_) h
      refine Eq.trans ?_ (congrArg ((x : ComposableArrows _ d.unop.len) ⋙ ·)
        Functor.Fiber.fiberInclusion_comp_eq_const).symm
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        ((Category.id_comp _).trans (Category.id_comp _)).symm)
  have next : ∀ k (G : Stage k), ∃ G' : Stage (k + 1),
      ∀ d x hx hx', G'.1.app d ⟨x, hx'⟩ = G.1.app d ⟨x, hx⟩ := by
    rintro k ⟨G, hGq, hGA, hGF⟩
    obtain ⟨G', hG'q, hG'⟩ := exists_skeletalMap_succ hq hd k G hGq hGA hGF
    exact ⟨⟨G', hG'q, fun d x hx hx' => (hG' d x (Or.inl hx) hx').trans (hGA d x hx _),
      fun S d x hx => (hG' d _ (hfib k S d x) hx).trans (hGF S d x _)⟩, hG'⟩
  choose next hnext using next
  obtain ⟨G₁, h₁⟩ := exists_skeletalMap_one hd
  let seq : ∀ k, Stage k := fun k => k.rec ⟨G₁, h₁⟩ next
  have compat : ∀ {k l : ℕ} (h : k ≤ l) d x (hx : x ∈ (skeletalPart P A (k + 1)).obj d),
      (seq l).1.app d ⟨x, hmono (Nat.succ_le_succ h) d hx⟩ = (seq k).1.app d ⟨x, hx⟩ := by
    intro k l h d x hx
    induction h with
    | refl => rfl
    | @step l h ih => exact (hnext l (seq l) d x _ _).trans ih
  have htop : ∀ {k : ℕ} d (x : (nerve J).obj d), d.unop.len ≤ k →
      x ∈ (skeletalPart P A (k + 1)).obj d := fun {k} d x h =>
    Or.inr (show _ ∈ ((nerve B).skeleton (k + 1)).obj (op ⦋d.unop.len⦌) from
      (nerve B).mem_skeleton _ (Nat.lt_succ_of_le h))
  let G : nerve J ⟶ V :=
    { app := fun d => ↾fun x => (seq d.unop.len).1.app d ⟨x, htop d x le_rfl⟩
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => by
        have h₁ := compat (le_max_left d'.unop.len d.unop.len) d' ((nerve J).map φ x)
          (htop _ _ le_rfl)
        have h₂ := compat (le_max_right d'.unop.len d.unop.len) d x (htop _ _ le_rfl)
        exact h₁.symm.trans ((NatTrans.naturality_apply _ φ _).trans (congrArg (V.map φ) h₂)) }
  refine ⟨G, ?_, ?_, fun S => ?_⟩
  · ext d x
    exact congrArg (fun φ => φ.app d ⟨x, htop d x le_rfl⟩) (seq d.unop.len).2.1
  · ext d ⟨x, hx⟩
    exact (seq d.unop.len).2.2.1 d x hx _
  · ext d x
    exact (seq d.unop.len).2.2.2 S d x _

end FieldTheoryResults.DefectTriple

end
