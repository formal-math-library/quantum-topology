import Canon.Lemmas.FactorizationHomology.Particles.Components
import Canon.Lemmas.FactorizationHomology.Particles.EdgeCocycles
import Canon.Lemmas.FactorizationHomology.Particles.Spaces
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Maps of configurations over the line

Maps between the configurations on the parts of a surface over all families of open subsets of the
line, which commute with inclusions, are maps between the configurations on single parts, and these
respect unions of configurations.

## Main definitions and results

* `FactorizationHomology.ParticleKind.atMember`: the map on a single part.
* `FactorizationHomology.ParticleKind.union`: the union of configurations on two parts.
* `FactorizationHomology.ParticleKind.areNaturallyEquivalent_union`: the maps respect unions.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve InfinityCat TopologicalSpace
open OperadicNerve.Fam (simplexMap_constSimplex)

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool} (K : ParticleKind s) {X Y : Families s} (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}

/-- A morphism carries a simplex of particles when one of its embeddings does. -/
theorem carriesSimplex_constSimplex_iff {i : Fin X.1} {j : Fin Y.1} {σ : K.Simplex (X.2 i) d}
    {τ : K.Simplex (Y.2 j) d} : K.CarriesSimplex (constSimplex f d) i j σ τ ↔
      ∃ g : X.2 i ⟶ Y.2 j, f.1 i = Sum.inr ⟨j, g⟩ ∧ K.push g σ = τ := by
  have key {g : X.2 i ⟶ Y.2 j} (hg : f.1 i = Sum.inr ⟨j, g⟩) :
      K.CarriesSimplex (constSimplex f d) i j σ (K.push g σ) := fun p =>
    ⟨g, (congrArg (fun h => h.1 i) (simplexMap_constSimplex f d p)).trans hg, rfl⟩
  refine ⟨fun h => ?_, fun ⟨g, hg, h⟩ => h ▸ key hg⟩
  obtain ⟨g, hg, -⟩ := h (stdSimplex.vertex 0)
  rw [simplexMap_constSimplex] at hg
  exact ⟨g, hg, (key hg).unique h⟩

/-- The particles that a morphism of families moves to a member of its target. -/
theorem mem_prod_map (x : (K.prod.obj X).carrier.obj d) (j : Fin Y.1) (τ : K.Simplex (Y.2 j) d) :
    τ ∈ (((underlying K.prod).map f : (K.prod.obj X).carrier ⟶ (K.prod.obj Y).carrier).app d
      x j).1 ↔ ∃ i, ∃ g : X.2 i ⟶ Y.2 j, f.1 i = Sum.inr ⟨j, g⟩ ∧
        ∃ σ ∈ (x i).1, K.push g σ = τ := by
  have h : (((underlying K.prod).map f : (K.prod.obj X).carrier ⟶ (K.prod.obj Y).carrier).app d
      x j) = K.images (constSimplex f d) rfl j (fun i => x i.1) := by
    rw [underlying_map]
    rfl
  rw [h]
  constructor
  · rintro ⟨i, σ, hσ, h⟩
    obtain ⟨g, hg, e⟩ := (K.carriesSimplex_constSimplex_iff f).1 h
    exact ⟨i, g, hg, σ, hσ, e⟩
  · rintro ⟨i, g, hg, σ, hσ, e⟩
    have h := (K.carriesSimplex_constSimplex_iff f).2 ⟨g, hg, e⟩
    exact ⟨⟨i, h.index_eq⟩, σ, hσ, h⟩

variable {K} {M : Surface.{0} s} {p p' p'' : C(M, ℝ)}

/-- The particles that an inclusion of subsets of the line moves to a member. -/
theorem mem_move {X Y : IntervalOp.Fam.{0} Set.univ} (m : X ⟶ Y) (x : (K.partConfig p X).obj d)
    (j : Fin Y.card) (τ : K.Simplex (part p (Y.down.2 j)) d) :
    τ ∈ ((K.move p m).app d x j).1 ↔ ∃ i, ∃ h : m.down.1 i = some j, ∃ σ ∈ (x i).1,
        K.push (M.homOfLE (Surface.preimageOpens_mono (m.down.2.2 i j h))) σ = τ := by
  refine (K.mem_prod_map (partsHom p m) x j τ).trans (exists_congr fun i => ?_)
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨hi, rfl⟩ := (M.preimageComponent_eq_inr_iff p (fun _ => Set.mem_univ _) m g).1 hg
    exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    exact ⟨_, M.preimageComponent_of_eq_some p (fun _ => Set.mem_univ _) m hi, h⟩

/-! ### Single parts -/

section Single

variable {U : {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U}}

/-- The configuration on the only member of a family. -/
abbrev memberProj (K : ParticleKind s) (p : C(M, ℝ))
    (U : {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U}) :
    K.partConfig p (.single U.2) ⟶ K.config (part p U) :=
  piSSetProj (0 : Fin 1)

/-- A configuration on a part, on a family with one member. -/
def ofMember (K : ParticleKind s) (p : C(M, ℝ))
    (U : {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U}) :
    K.config (part p U) ⟶ K.partConfig p (.single U.2) :=
  piSSetLift fun _ => 𝟙 _

/-- Families with one member have no other configurations. -/
theorem memberProj_ofMember : K.memberProj p U ≫ K.ofMember p U = 𝟙 _ :=
  piSSet_hom_ext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    rfl

/-- The map of configurations on a single part. -/
def atMember (θ : K.partConfig p (.single U.2) ⟶ K.partConfig p' (.single U.2)) :
    K.config (part p U) ⟶ K.config (part p' U) :=
  K.ofMember p U ≫ θ ≫ K.memberProj p' U

theorem memberProj_atMember (θ : K.partConfig p (.single U.2) ⟶ K.partConfig p' (.single U.2)) :
    K.memberProj p U ≫ atMember θ = θ ≫ K.memberProj p' U := by
  rw [atMember, ← Category.assoc, memberProj_ofMember, Category.id_comp]

theorem atMember_comp (θ : K.partConfig p (.single U.2) ⟶ K.partConfig p' (.single U.2))
    (θ' : K.partConfig p' (.single U.2) ⟶ K.partConfig p'' (.single U.2)) :
    atMember θ ≫ atMember θ' = atMember (θ ≫ θ') := by
  rw [atMember, Category.assoc, Category.assoc, memberProj_atMember]
  rfl

/-- Equivalent maps are equivalent on single parts. -/
theorem areNaturallyEquivalent_atMember
    {θ θ' : K.partConfig p (.single U.2) ⟶ K.partConfig p' (.single U.2)}
    (h : AreNaturallyEquivalent θ θ') : AreNaturallyEquivalent (atMember θ) (atMember θ') :=
  (h.comp_right (K.memberProj p' U)).comp_left (K.ofMember p U)

/-- Equivalences have inverses on single parts. -/
theorem exists_inverse_atMember
    {θ : K.partConfig p (.single U.2) ⟶ K.partConfig p' (.single U.2)} (hθ : IsEquivalence θ) :
    ∃ χ : K.config (part p' U) ⟶ K.config (part p U),
      AreNaturallyEquivalent (atMember θ ≫ χ) (𝟙 _) ∧
        AreNaturallyEquivalent (χ ≫ atMember θ) (𝟙 _) := by
  obtain ⟨_, _, G, hG, hG'⟩ := hθ
  have h {q : C(M, ℝ)} : atMember (𝟙 (K.partConfig q (.single U.2))) = 𝟙 _ := rfl
  refine ⟨atMember G, ?_, ?_⟩ <;> rw [atMember_comp, ← h]
  · exact areNaturallyEquivalent_atMember hG.symm
  · exact areNaturallyEquivalent_atMember hG'

variable {L : ParticleKind s} {ι : Type} [Finite ι] (D : Decay K L ι)

/-- The decay of the particles on a single part. -/
theorem partDecay_memberProj :
    partDecay D p (.single U.2) ≫ L.memberProj p U = K.memberProj p U ≫ D.config (part p U) := by
  rw [partDecay, underlying_map]
  rfl

/-- Maps that commute with a decay commute with it on single parts. -/
theorem areNaturallyEquivalent_decay
    {η : K.partConfig p (.single U.2) ⟶ K.partConfig p' (.single U.2)}
    {θ : L.partConfig p (.single U.2) ⟶ L.partConfig p' (.single U.2)}
    (h : AreNaturallyEquivalent (partDecay D p _ ≫ θ) (η ≫ partDecay D p' _)) :
    AreNaturallyEquivalent (atMember η ≫ D.config (part p' U))
      (D.config (part p U) ≫ atMember θ) := by
  have h' := ((h.comp_right (L.memberProj p' U)).comp_left (K.ofMember p U)).symm
  rw [Category.assoc, Category.assoc, partDecay_memberProj, ← memberProj_atMember,
    ← Category.assoc (partDecay D p _), partDecay_memberProj] at h'
  exact h'

end Single

/-! ### Unions -/

/-- The morphism of families that keeps one member. -/
def keep (X : IntervalOp.Fam.{0} Set.univ) (i : Fin X.card) : X ⟶ .single (X.down.2 i).2 :=
  IntervalOp.Fam.homMk (fun j => if j = i then some 0 else none) (by
    have key {j k} (h : (if j = i then some (0 : Fin 1) else none) = some k) : j = i := by
      by_contra hj
      simp [hj] at h
    exact ⟨fun j j' k h h' hne => absurd ((key h).trans (key h').symm) hne,
      fun j k h => by rw [key h]⟩)

/-- It gives the projection of the product. -/
theorem move_keep (X : IntervalOp.Fam.{0} Set.univ) (i : Fin X.card) :
    K.move p (keep X i) ≫ K.memberProj p (X.down.2 i) = piSSetProj i := by
  ext d x
  refine Subtype.ext (Set.ext fun τ => (mem_move (keep X i) x (0 : Fin 1) τ).trans ?_)
  constructor
  · rintro ⟨j, h, σ, hσ, rfl⟩
    obtain rfl : j = i := by
      by_contra hj
      simp [keep, hj] at h
    rwa [M.homOfLE_refl, push_id]
  · exact fun hτ => ⟨i, if_pos rfl, τ, hτ, by rw [M.homOfLE_refl, push_id]⟩

section

variable {U : Fin 2 → {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U}}
  {V : {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U}} (h : ∀ i, (U i).1 ⊆ V.1)
  (hU : Disjoint (U 0).1 (U 1).1)

/-- Two configurations on parts, on a family with two members. -/
def ofPair (K : ParticleKind s) (p : C(M, ℝ))
    (U : Fin 2 → {U : Set ℝ // IntervalOp.IsDiscLike Set.univ U}) :
    K.config (part p (U 0)) ⊗ K.config (part p (U 1)) ⟶ K.partConfig p (.of U) :=
  piSSetLift fun i => match i with
    | 0 => fst _ _
    | 1 => snd _ _

/-- The inclusions of two disjoint subsets in a third one. -/
def join : IntervalOp.Fam.of U ⟶ IntervalOp.Fam.single.{0} V.2 :=
  IntervalOp.Fam.homMk (fun _ => some (0 : Fin 1)) ⟨fun (i i' : Fin 2) _ _ _ hne => by
    change Disjoint (U i).1 (U i').1
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hne
    · exact hU
    · exact hU.symm
    · exact absurd rfl hne, fun i _ _ => h i⟩

/-- The union of configurations on two disjoint parts of a third one. -/
def union (K : ParticleKind s) (p : C(M, ℝ)) :
    K.config (part p (U 0)) ⊗ K.config (part p (U 1)) ⟶ K.config (part p V) :=
  K.ofPair p U ≫ K.move p (join h hU) ≫ K.memberProj p V

theorem union_app (S : (K.config (part p (U 0))).obj d) (T : (K.config (part p (U 1))).obj d) :
    ((union h hU K p).app d (S, T)).1 = K.push (M.homOfLE fun _ hx => h 0 hx) '' S.1 ∪
      K.push (M.homOfLE fun _ hx => h 1 hx) '' T.1 := by
  refine Set.ext fun τ => (mem_move (join h hU) _ (0 : Fin 1) τ).trans ?_
  constructor
  · rintro ⟨i, hi, σ, hσ, rfl⟩
    revert i
    exact Fin.forall_fin_two.2
      ⟨fun _ σ hσ => Or.inl ⟨σ, hσ, rfl⟩, fun _ σ hσ => Or.inr ⟨σ, hσ, rfl⟩⟩
  · rintro (⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩)
    · exact ⟨(0 : Fin 2), rfl, σ, hσ, h⟩
    · exact ⟨(1 : Fin 2), rfl, σ, hσ, h⟩

variable {θ : ∀ X, K.partConfig p X ⟶ K.partConfig p' X}
  (hθ : ∀ {X Y} (m : X ⟶ Y), AreNaturallyEquivalent (K.move p m ≫ θ Y) (θ X ≫ K.move p' m))

include hθ

/-- Maps that commute with the inclusions are determined by those on single parts. -/
theorem areNaturallyEquivalent_proj (X : IntervalOp.Fam.{0} Set.univ) (i : Fin X.card) :
    AreNaturallyEquivalent (θ X ≫ piSSetProj i)
      (piSSetProj i ≫ atMember (θ (.single (X.down.2 i).2))) := by
  have h := ((hθ (keep X i)).comp_right (K.memberProj p' (X.down.2 i))).symm
  rw [Category.assoc, Category.assoc, move_keep, ← memberProj_atMember, ← Category.assoc,
    move_keep] at h
  exact h

/-- **Maps that commute with the inclusions respect unions.** -/
theorem areNaturallyEquivalent_union : AreNaturallyEquivalent
    (union h hU K p ≫ atMember (θ (.single V.2)))
      ((atMember (θ (.single (U 0).2)) ⊗ₘ atMember (θ (.single (U 1).2))) ≫ union h hU K p') := by
  have e : lift (K.ofPair p U ≫ θ (.of U) ≫ piSSetProj 0)
      (K.ofPair p U ≫ θ (.of U) ≫ piSSetProj 1) ≫ K.ofPair p' U = K.ofPair p U ≫ θ (.of U) :=
    piSSet_hom_ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h₁ := ((hθ (join h hU)).comp_right (K.memberProj p' V)).comp_left (K.ofPair p U)
  have h₂ (i : Fin 2) := (areNaturallyEquivalent_proj hθ (.of U) i).comp_left (K.ofPair p U)
  have h₃ := ((h₂ 0).prod_lift (h₂ 1)).comp_right (union h hU K p')
  rw [Category.assoc, Category.assoc, ← memberProj_atMember] at h₁
  rw [union, ← Category.assoc (lift _ _), e, Category.assoc] at h₃
  exact h₁.trans h₃

/-- Maps that commute with the inclusions keep the empty configuration. -/
theorem atMember_app_eq_empty (S : (K.config (part p V)) _⦋0⦌) (hS : S.1 = ∅) :
    ((atMember (θ (.single V.2))).app _ S).1 = ∅ := by
  let X : IntervalOp.Fam.{0} Set.univ := .of (k := 0) Fin.elim0
  let m : X ⟶ .single V.2 := IntervalOp.Fam.homMk (fun i : Fin 0 => i.elim0)
    ⟨fun i : Fin 0 => i.elim0, fun i : Fin 0 => i.elim0⟩
  have hm {q : C(M, ℝ)} (x : (K.partConfig q X) _⦋0⦌) :
      ((K.move q m ≫ K.memberProj q V).app _ x).1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun τ hτ =>
      let ⟨i, _⟩ := (mem_move m x (0 : Fin 1) τ).1 hτ
      Fin.elim0 i
  let x : (K.partConfig p X) _⦋0⦌ := fun i : Fin 0 => i.elim0
  have h := (hθ m).comp_right (K.memberProj p' V)
  rw [Category.assoc, Category.assoc, ← memberProj_atMember, ← Category.assoc] at h
  obtain ⟨H, h₀, h₁, -⟩ := h
  have key := AnnulusReversal.Homotopic.eq (N := fun T : (K.config (part p' V)) _⦋0⦌ => T.1 = ∅)
    (fun e => propext (Set.image_eq_empty.trans Set.image_eq_empty.symm)) ⟨H, h₀, h₁⟩ x
  obtain rfl : (K.move p m ≫ K.memberProj p V).app _ x = S := Subtype.ext ((hm x).trans hS.symm)
  exact key.mpr (hm _)

end

end FactorizationHomology.ParticleKind

end
