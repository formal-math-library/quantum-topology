/-
The splitting of families of unions of cubes keeps coCartesian edges.
-/
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope
import Canon.Lemmas.FactorizationHomology.Properties.UnionsOfCubes
import Canon.Lemmas.FactorizationHomology.SingleCubes
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Splitting families of unions of cubes keeps coCartesian edges

The replacement of every family of unions of cubes by the family of its cubes, one to a member,
sends an exact morphism to a morphism that covers every cube of its target, hence to one that
drops cubes and renumbers the others.  So it sends coCartesian edges to coCartesian edges
(Lurie, *Higher algebra*, 2.2.4.1).

## Main results

* `FieldTheoryResults.DefectTriple.exists_replacement_app_edge`: the value on a morphism.
* `FieldTheoryResults.DefectTriple.exists_singles_homotopy`: the homotopy, with the coCartesian edges kept.
* `FieldTheoryResults.DefectTriple.exists_singles_homotopy_restrict`: its restriction to single cubes.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite Topology MonoidalCategory CartesianMonoidalCategory
open InfinityCat FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

section Replacement

open CoherentNerve SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {O : C → C} {u : ∀ a, O a ⟶ a}
  (h : ∀ (a b : C) (d : SimplexCategoryᵒᵖ) (z : (sHom (O a) b).obj d),
    ∃! y : (sHom (O a) (O b)).obj d, sComp y (constSimplex (u b) d) = z)

/-- The start of the replacement sends a morphism to its lift along the replacing morphisms. -/
theorem exists_replacement_app_edge {a b : C} (f : a ⟶ b) :
    ∃ y : O a ⟶ O b, y ≫ u b = u a ≫ f ∧
      (ι₀ ≫ replacement h).app (op ⦋1⦌)
          ((CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        (CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ y) := by
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    (ι₀ ≫ replacement h).app (op ⦋1⦌)
      ((CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  let y : O a ⟶ O b := (underlying T).map
    (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  refine ⟨y, (homEquiv' _ _).injective ?_, eq_ofOrderFunctor_mk₁ T⟩
  refine ((sComp_homEquiv'_constSimplex y (u b)).symm.trans ?_).trans
    (sComp_constSimplex_homEquiv' (u a) f)
  let i₀ : SimplicialThickening (ULift.{v} (Fin 2)) := SimplicialThickening.mk ⟨0⟩
  let i₁ : SimplicialThickening (ULift.{v} (Fin 2)) := SimplicialThickening.mk ⟨1⟩
  refine (congrArg (fun x => sComp x (constSimplex (u b) (op ⦋0⦌)))
    ((congrArg (homEquiv' (T.obj i₀) (T.obj i₁))
      (underlying_map T (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))).trans
      ((homEquiv' (T.obj i₀) (T.obj i₁)).apply_symm_apply _))).trans ?_
  refine (sComp_endLift h (s := (0 : Fin 2)) (t := 0) le_rfl _).trans ?_
  refine congrArg (sComp _) ?_
  exact ((homEquiv' _ _).symm_apply_eq.1 ((underlying_map _ _).symm.trans
    (underlying_ofOrderFunctor_map_edgePath (down.{v} 1 ⋙ ComposableArrows.mk₁ f)
      ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))

end Replacement

variable {n : ℕ}

/-- A rectilinear map of the cube onto itself is the identity. -/
theorem rectMap_eq_one_of_surjective {ρ : RectMap n} (hρ : Function.Surjective ρ.apply) :
    ρ = RectMap.one := by
  have key : ∀ i, ρ.scale i = 1 ∧ ρ.shift i = 0 := fun i => by
    have hle : |ρ.shift i| + ρ.scale i ≤ 1 := (ρ.2 i).2
    have hpos := ρ.scale_pos i
    obtain ⟨hl, hu⟩ := abs_le.1 (le_sub_iff_add_le.2 hle)
    have hb : ∀ z : ℝ, |z| < 1 → |z - ρ.shift i| < ρ.scale i := fun z hz => by
      obtain ⟨x, hx⟩ := hρ ⟨fun _ => z, fun _ => hz⟩
      have h := congrFun (congrArg Subtype.val hx) i
      change ρ.scale i * x.1 i + ρ.shift i = z at h
      rw [← h, add_sub_cancel_right, abs_mul, abs_of_pos hpos]
      exact mul_lt_of_lt_one_right hpos (x.2 i)
    have h1 : ρ.shift i + ρ.scale i = 1 := by
      by_contra hne
      have hlt : ρ.shift i + ρ.scale i < 1 := lt_of_le_of_ne (by linarith) hne
      have := (abs_lt.1 (hb ((ρ.shift i + ρ.scale i + 1) / 2)
        (abs_lt.2 ⟨by linarith, by linarith⟩))).2
      linarith
    have h2 : ρ.shift i - ρ.scale i = -1 := by
      by_contra hne
      have hlt : -1 < ρ.shift i - ρ.scale i := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      have := (abs_lt.1 (hb ((ρ.shift i - ρ.scale i - 1) / 2)
        (abs_lt.2 ⟨by linarith, by linarith⟩))).1
      linarith
    exact ⟨by linarith, by linarith⟩
  exact RectMap.ext (funext fun i => (key i).1) (funext fun i => (key i).2)

/-- A morphism of families covers the points of its target. -/
def Covers {X Y : FrFam.{w} n} (f : X ⟶ Y) : Prop :=
  ∀ j (q : (Y.piece j).pts), ∃ i ε p, f.1 i = Sum.inr ⟨j, ε⟩ ∧ ε.map p = q

/-- An exact morphism covers. -/
theorem covers_of_isExact {X Y : FrFam.{w} n} {f : X ⟶ Y} (hf : FrFam.Hom.IsExact f) :
    Covers f := fun j q => by
  obtain ⟨⟨i, hi⟩, p, hp⟩ := (hf j).exists_map_eq q
  exact ⟨i, _, p, FrFam.Hom.emb_spec f hi, hp⟩

/-- Composites of covering morphisms cover. -/
theorem Covers.comp {X Y Z : FrFam.{w} n} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Covers f)
    (hg : Covers g) : Covers (f ≫ g) := fun k q => by
  obtain ⟨j, δ, r, hj, rfl⟩ := hg k q
  obtain ⟨i, ε, p, hi, rfl⟩ := hf j r
  refine ⟨i, δ.comp ε, p, ?_, rfl⟩
  rw [FrFam.comp_val, hi]
  exact FrFam.Slot.comp_inr_inr g.1 j ε hj

/-- The first factor of a covering composite whose second factor forgets no member covers. -/
theorem Covers.of_comp {X Y Z : FrFam.{w} n} {f : X ⟶ Y} {g : Y ⟶ Z} (hfg : Covers (f ≫ g))
    (hne : ∀ j, FrFam.Hom.index g j ≠ none) : Covers f := fun j q => by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hne j)
  obtain ⟨δ, hδ⟩ := FrFam.Hom.exists_slot g hk
  obtain ⟨i, ε, p, hi, hp⟩ := hfg k (δ.map q)
  rw [FrFam.comp_val] at hi
  rcases hf : f.1 i with z | ⟨j', η⟩
  · rw [hf, FrFam.Slot.comp_inl] at hi
    exact (Sum.inl_ne_inr hi).elim
  rw [hf] at hi
  rcases hg : g.1 j' with z | ⟨k', δ'⟩
  · rw [FrFam.Slot.comp_inr_inl g.1 j' η hg] at hi
    exact (Sum.inl_ne_inr hi).elim
  rw [FrFam.Slot.comp_inr_inr g.1 j' η hg] at hi
  obtain ⟨rfl, hε⟩ := Sigma.mk.inj (Sum.inr.inj hi)
  obtain rfl := eq_of_heq hε
  obtain rfl : j' = j := by
    by_contra hjj
    exact Set.disjoint_left.1 (g.2 j' j k' δ' δ hjj hg hδ)
      ⟨η.map p, rfl⟩ ⟨q, hp.symm⟩
  obtain rfl : δ' = δ := eq_of_heq
    (Sigma.mk.inj (Sum.inr.inj (hg.symm.trans hδ))).2
  exact ⟨i, η, p, hf, δ'.injective_map hp⟩

/-- A covering morphism of families of single cubes is strictly coCartesian: it drops cubes and
renumbers the others. -/
theorem isStrictlyCoCartesian_of_covers {a b : RectFam.{w} n}
    (ha : ∀ p, a.1.piece p = Sum.inl 1) (hb : ∀ p, b.1.piece p = Sum.inl 1) (f : a ⟶ b)
    (hf : Covers f.1) : CoherentNerve.IsStrictlyCoCartesian (RectFam.index.{w} n) f := by
  classical
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
  obtain ⟨l, N, rfl⟩ := RectFam.exists_eq_cubes b
  obtain rfl : k = fun _ => 1 := funext fun p => Sum.inl.inj (ha p)
  obtain rfl : N = fun _ => 1 := funext fun p => Sum.inl.inj (hb p)
  let α : Fin m → Option (Fin l) := FrFam.Hom.index f.1
  have : PreconnectedSpace (Fin 1 × Cube n) := inferInstance
  have hfull : ∀ {i j} (h : α i = some j),
      Function.Surjective (FrFam.Hom.emb f.1 h).map := fun {i j} h q => by
    let R : {i // α i = some j} → Set (Fin 1 × Cube n) := fun i =>
      Set.range (FrFam.Hom.emb f.1 i.2).map
    have hR : ∀ q', ∃ i, q' ∈ R i := fun q' => by
      obtain ⟨i', ε, p, hi', hp⟩ := hf j q'
      refine ⟨⟨i', FrFam.Hom.index_of_eq_inr f.1 hi'⟩, p, ?_⟩
      rw [FrFam.Hom.emb_eq f.1 hi']
      exact hp
    have hcompl : (R ⟨i, h⟩)ᶜ = ⋃ i' : {i' : {i // α i = some j} // i' ≠ ⟨i, h⟩}, R i'.1 := by
      ext q'
      refine ⟨fun hq => ?_, fun hq hq' => ?_⟩
      · obtain ⟨i', hi'⟩ := hR q'
        exact Set.mem_iUnion.2 ⟨⟨i', fun hii => hq (hii ▸ hi')⟩, hi'⟩
      · obtain ⟨⟨i', hne⟩, hi'⟩ := Set.mem_iUnion.1 hq
        exact Set.disjoint_left.1 (FrFam.Hom.disjoint_emb f.1 i' ⟨i, h⟩ hne) hi' hq'
    have ho : ∀ i, IsOpen (R i) := fun i =>
      (FrFam.Hom.emb f.1 i.2).isOpenEmbedding_map.isOpen_range
    have hcl : IsClosed (R ⟨i, h⟩) :=
      isOpen_compl_iff.1 (hcompl ▸ isOpen_iUnion fun i' => ho i'.1)
    have := IsClopen.eq_univ ⟨hcl, ho _⟩ ⟨_, ((0 : Fin 1), cubeCentre n), rfl⟩
    exact (this ▸ Set.mem_univ q : q ∈ R ⟨i, h⟩)
  have hone : ∀ j, ∃ i, α i = some j ∧ ∀ i', α i' = some j → i' = i := fun j => by
    obtain ⟨i, ε, p, hi, -⟩ := hf j ((0 : Fin 1), cubeCentre n)
    have hi' := FrFam.Hom.index_of_eq_inr f.1 hi
    refine ⟨i, hi', fun i' h => ?_⟩
    by_contra hne
    obtain ⟨p', hp'⟩ := hfull h ((FrFam.Hom.emb f.1 hi').map p)
    exact Set.disjoint_left.1
      (FrFam.Hom.disjoint_emb f.1 ⟨i', h⟩ ⟨i, hi'⟩ fun e => hne (congrArg Subtype.val e))
      ⟨p', hp'⟩ ⟨p, rfl⟩
  choose g hg hguniq using hone
  let e : ∀ j, (Σ _ : {i // α i = some j}, Fin 1) ≃ Fin 1 := fun j =>
    Equiv.ofBijective (fun _ => 0)
      ⟨fun z z' _ => Sigma.ext (Subtype.ext ((hguniq j _ z.1.2).trans (hguniq j _ z'.1.2).symm))
          (heq_of_eq (Subsingleton.elim _ _)),
        fun c => ⟨⟨⟨g j, hg j⟩, 0⟩, Subsingleton.elim _ _⟩⟩
  have hfe : f = RectFam.unionHom (k := fun _ => 1) (α := α) (N := fun _ => 1) e := by
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    rcases hi : α i with _ | j
    · exact (FrFam.Hom.eq_inl_of_index f.1 hi).trans (FrFam.Hom.eq_inl_of_index
        (RectFam.unionHom (k := fun _ => 1) (α := α) (N := fun _ => 1) e).1
        ((congrFun (RectFam.index_unionHom _) i).trans hi)).symm
    refine (FrFam.Hom.emb_spec f.1 hi).trans (Eq.trans ?_
      (RectFam.unionSlot_of_some (k := fun _ => 1) (N := fun _ => 1) e hi).symm)
    have hrect : (FrFam.Hom.emb f.1 hi).IsRect := by
      have := f.2 i
      rw [FrFam.Hom.emb_spec f.1 hi] at this
      exact this
    refine congrArg (fun ε => (Sum.inr ⟨j, ε⟩ : FrFam.Slot (Sum.inl 1 : Piece n)
      (RectFam.cubesFam.{w} (n := n) fun _ : Fin l => 1)))
      (Emb1.eq_of_isRect_of_map_eq hrect (Emb1.isRect_inclCubes _ _)
        (ContinuousMap.ext fun ⟨c, y⟩ => ?_))
    obtain ⟨c', ρ, hρ⟩ := hrect.1.exists_rectMap c
    have hs : Function.Surjective ρ.apply := fun z => by
      obtain ⟨⟨c₁, x⟩, hx⟩ := hfull hi ((0 : Fin 1), z)
      obtain rfl : c₁ = c := Subsingleton.elim _ _
      exact ⟨x, congrArg Prod.snd ((hρ x).symm.trans hx)⟩
    refine (hρ y).trans ?_
    rw [rectMap_eq_one_of_surjective hs, RectMap.apply_one]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  rw [hfe]
  exact RectFam.isStrictlyCoCartesian_unionHom (k := fun _ => 1) (α := α) (N := fun _ => 1) e

/-- The families of unions of cubes are split in families of single cubes by a map that keeps
coCartesian edges, with a homotopy to the identity whose components are coCartesian. -/
theorem exists_singles_homotopy (n : ℕ) :
    ∃ (σ : (cubeFamilies.{w} n : SSet.{w}) ⟶ (singleCubes.{w} n : SSet.{w}))
      (H : (cubeFamilies.{w} n : SSet.{w}) ⊗ Δ[1] ⟶ (cubeFamilies.{w} n : SSet.{w})),
      ι₀ ≫ H = σ ≫ (singleCubes n).ι ∧ ι₁ ≫ H = 𝟙 _ ∧
      (∀ v : (cubeFamilies.{w} n : SSet.{w}) _⦋0⦌, IsCoCartesianEdge (cubeFamilies.proj.{w} n)
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H))) ∧
      ∀ e : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌, IsCoCartesianEdge (cubeFamilies.proj.{w} n) e →
        IsCoCartesianEdge (cubeFamilies.proj.{w} n) (σ.app _ e).1 := by
  choose O u hO hne hu hstr hr using RectFam.exists_singles.{w} (n := n)
  have h : ∀ (a b : RectFam.{w} n) (d : SimplexCategoryᵒᵖ)
      (z : (SimplicialCategory.sHom (O a) b).obj d),
      ∃! y : (SimplicialCategory.sHom (O a) (O b)).obj d,
        CoherentNerve.sComp y (CoherentNerve.constSimplex (u b) d) = z := fun a b _ z =>
    RectFam.existsUnique_sComp_of_isExact (hO a) (hne b) (hu b) (hr b (O a)) z
  let N := RectFam.nerveIso.{w} (n := n)
  let R := CoherentNerve.replacement h
  let H := N.inv ▷ Δ[1] ≫ R ≫ N.hom
  have hH : ι₀ ≫ H = N.inv ≫ (ι₀ ≫ R) ≫ N.hom := by
    simp only [H]
    rw [ι₀_comp_assoc, Category.assoc]
  let σ : (cubeFamilies.{w} n : SSet.{w}) ⟶ (singleCubes.{w} n : SSet.{w}) :=
    Subcomplex.lift (ι₀ ≫ H) (range_le_fullSubcomplex _ fun v p => hO _ p)
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have hp := (isCoCartesianFibration_cubeFamilies.{w} n).1
  have hedge : ∀ {a b : RectFam.{w} n} (f : a ⟶ b),
      (N.hom.app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f))).1 =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) := fun f =>
    RectFam.nerveMap_app_edge f
  have hstrict : ∀ {a b : RectFam.{w} n} (f : a ⟶ b),
      CoherentNerve.IsStrictlyCoCartesian (RectFam.index.{w} n) f →
      IsCoCartesianEdge (cubeFamilies.proj.{w} n) (N.hom.app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :=
    fun f hf => (congrArg (IsCoCartesianEdge _) (Subtype.ext (hedge f))).mpr
      (RectFam.isCoCartesianEdge_of_isStrictlyCoCartesian f hf (hedge f ▸ (N.hom.app _ _).2))
  have hinv : ∀ S, N.inv.app (op ⦋1⦌) (N.hom.app (op ⦋1⦌) S) = S := fun S =>
    congrArg (fun φ => φ.app (op ⦋1⦌) S) N.hom_inv_id
  refine ⟨σ, H, (Subcomplex.lift_ι _ _).symm, ?_, fun v => ?_, fun ε hε => ?_⟩
  · simp only [H, R]
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, CoherentNerve.ι₁_comp_replacement,
      Category.id_comp]
    exact N.inv_hom_id
  · obtain ⟨S, rfl⟩ : ∃ S, N.hom.app _ S = v :=
      ⟨N.inv.app _ v, congrArg (fun f => f.app _ v) N.inv_hom_id⟩
    let T : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1))) (RectFam.{w} n) := S
    refine (congrArg (IsCoCartesianEdge _) ?_).mpr (hstrict _ (hstr (T.obj ⟨⟨0⟩⟩)))
    rw [← CoherentNerve.replacement_app_edge h T]
    change N.hom.app _ (R.app _ (N.inv.app _ _, _)) = _
    refine congrArg (N.hom.app _) (congrArg (R.app _) (Prod.ext ?_ ?_))
    · refine Eq.trans (congrArg (N.inv.app _) ?_) ((SSet.σ_naturality_apply N.inv 0 _).trans
        (congrArg _ (congrArg (fun f => f.app _ S) N.hom_inv_id)))
      exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
        (cubeFamilies.{w} n : SSet.{w}).map g.op _) (Subsingleton.elim _ _)
    · exact stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl)
  · obtain ⟨S, rfl⟩ : ∃ S, N.hom.app _ S = ε :=
      ⟨N.inv.app _ ε, congrArg (fun f => f.app _ ε) N.inv_hom_id⟩
    obtain ⟨a, b, f, rfl⟩ : ∃ (a b : RectFam.{w} n) (f : a ⟶ b),
        S = (CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
      ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ S⟩
    obtain ⟨k, e, he, hex, hes⟩ :=
      RectFam.exists_isExact_rect a (l := b.1.card) (FrFam.Hom.index f.1)
    obtain ⟨g, ⟨hgβ, hg⟩, -⟩ := hes b (𝟙 _) (op ⦋0⦌) (SimplicialCategory.homEquiv' a b f)
      ((RectFam.over_index_iff _ _).2 fun t => by
        rw [RectFam.homEquiv'_eq]
        exact he.symm.trans (Category.comp_id ((RectFam.index.{w} n).map e)).symm)
    let g' : RectFam.cubes.{w} (n := n) k ⟶ b := (SimplicialCategory.homEquiv' _ _).symm g
    have hfac : e ≫ g' = f := by
      apply (SimplicialCategory.homEquiv' a b).injective
      rw [← CoherentNerve.sComp_constSimplex_homEquiv', Equiv.apply_symm_apply]
      exact hg
    subst hfac
    let t := N.hom.app (op ⦋2⦌)
      ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋2⦌) (ComposableArrows.mk₂ e g'))
    have hd : ∀ (i : Fin 3) {c d : RectFam.{w} n} (x : c ⟶ d),
        (nerve (RectFam.{w} n)).δ i (ComposableArrows.mk₂ e g') = ComposableArrows.mk₁ x →
        (cubeFamilies.{w} n : SSet.{w}).δ i t = N.hom.app (op ⦋1⦌)
          ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ x)) :=
      fun i _ _ x hx =>
        (δ_naturality_apply N.hom i _).symm.trans (congrArg _
          ((δ_naturality_apply (CoherentNerve.ofNerve (RectFam.{w} n)) i _).symm.trans
            (congrArg _ hx)))
    have d₀ := hd 0 g' (nerve.δ₀_mk₂_eq _ _)
    have d₁ := hd 1 (e ≫ g') (nerve.δ₁_mk₂_eq _ _)
    have d₂ := hd 2 e (nerve.δ₂_mk₂_eq _ _)
    have hg'c := IsCoCartesianEdge.second_of_triangle hp t (d₂ ▸ hstrict e hes) (d₁ ▸ hε)
    have hidx : (RectFam.index.{w} n).map g' = 𝟙 _ := by
      simp only [g']
      rw [← hgβ 0]
      exact congrArg (fun x => (RectFam.index.{w} n).map
        ((SimplicialCategory.homEquiv' _ b).symm x))
        ((congrArg (fun φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
          (SimplicialCategory.sHom _ b).map φ.op g) (Subsingleton.elim _ (𝟙 _))).trans
            ((SimplicialCategory.sHom _ b).map_id_apply _ g)).symm
    have hginv : (cubeFamilies.{w} n : SSet.{w}).IsInvertibleEdge
        ((cubeFamilies.{w} n : SSet.{w}).δ 0 t) := by
      refine IsCoCartesianEdge.isInvertibleEdge_of_base hp (Edge.mk' _) hg'c ?_
      have hproj : (cubeFamilies.proj.{w} n).app _ (Edge.mk'
          ((cubeFamilies.{w} n : SSet.{w}).δ 0 t)).edge =
          ComposableArrows.mk₁ ((RectFam.index.{w} n).map g') := by
        change (cubeFamilies.proj.{w} n).app _ ((cubeFamilies.{w} n : SSet.{w}).δ 0 t) = _
        rw [d₀]
        change (FrOp.proj n).app _ (N.hom.app _ _).1 = _
        rw [hedge]
        exact FrOp.proj_app_edge g'.1
      rw [hproj, hidx]
      exact @isInvertibleEdge_nerve_mk₁ _ _ _ _ _ (IsIso.id _)
    let σ' := σ ≫ (singleCubes n).ι
    have hσ' : ∀ x, (σ.app (op ⦋1⦌) x).1 = σ'.app _ x := fun x => rfl
    rw [hσ']
    have key := IsCoCartesianEdge.long_of_triangle hp (σ'.app (op ⦋2⦌) t) ?_ ?_
    · rwa [← δ_naturality_apply, d₁] at key
    · rw [← δ_naturality_apply, d₂]
      obtain ⟨y, hy, hedgey⟩ := exists_replacement_app_edge h e
      have hyc := isStrictlyCoCartesian_of_covers (hO _) (hO _) y (Covers.of_comp
        (g := (u _).1) ((congrArg Covers (congrArg Subtype.val hy :)).mpr
          ((covers_of_isExact (hu a)).comp (covers_of_isExact hex))) (hne _))
      refine (congrArg (IsCoCartesianEdge _) ?_).mpr (hstrict y hyc)
      have eσ : σ' = N.inv ≫ (ι₀ ≫ R) ≫ N.hom := (Subcomplex.lift_ι _ _).trans hH
      rw [eσ]
      change N.hom.app _ ((ι₀ ≫ R).app _ (N.inv.app _ _)) = _
      rw [hinv]
      exact congrArg _ hedgey
    · rw [← δ_naturality_apply]
      exact isCoCartesianEdge_of_isInvertibleEdge hp (Edge.mk' _)
        (InfinityCat.LocalizationExistence.isInvertibleEdge_app σ' hginv)

/-- The homotopy of splitting into single cubes restricted to them. -/
theorem exists_singles_homotopy_restrict (n : ℕ) :
    ∃ (σ : (cubeFamilies.{w} n : SSet.{w}) ⟶ (singleCubes.{w} n : SSet.{w}))
      (H : (cubeFamilies.{w} n : SSet.{w}) ⊗ Δ[1] ⟶ (cubeFamilies.{w} n : SSet.{w}))
      (H₁ : (singleCubes.{w} n : SSet.{w}) ⊗ Δ[1] ⟶ (singleCubes.{w} n : SSet.{w})),
      H₁ ≫ (singleCubes n).ι = (singleCubes n).ι ▷ Δ[1] ≫ H ∧
      ι₀ ≫ H = σ ≫ (singleCubes n).ι ∧ ι₁ ≫ H = 𝟙 _ ∧
      (∀ v : (cubeFamilies.{w} n : SSet.{w}) _⦋0⦌, IsCoCartesianEdge (cubeFamilies.proj.{w} n)
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H))) ∧
      ∀ e : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌, IsCoCartesianEdge (cubeFamilies.proj.{w} n) e →
        IsCoCartesianEdge (cubeFamilies.proj.{w} n) (σ.app _ e).1 := by
  obtain ⟨σ, H, hσ, hH, hHc, hσc⟩ := exists_singles_homotopy.{w} n
  refine ⟨σ, H, Subcomplex.lift (B := singleCubes.{w} n) ((singleCubes.{w} n).ι ▷ Δ[1] ≫ H)
      (range_le_fullSubcomplex _ fun x => ?_), Subcomplex.lift_ι _ _, hσ, hH, hHc, hσc⟩
  obtain ⟨v, t⟩ := x
  obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := Fin.exists_fin_two.1 ⟨ε, rfl⟩
  · have h := (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v.1).2
    rw [show (σ.app _ v.1).1 = (ι₀ ≫ H).app _ v.1 from congrArg (fun φ => φ.app _ v.1) hσ.symm]
      at h
    exact h
  · have h := (vertex_mem_fullSubcomplex_iff _).1 v.2
    rw [show v.1 = (ι₁ ≫ H).app _ v.1 from congrArg (fun φ => φ.app _ v.1) hH.symm] at h
    exact h

end FieldTheoryResults.DefectTriple

end
