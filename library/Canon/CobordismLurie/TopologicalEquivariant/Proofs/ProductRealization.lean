import Canon.CobordismLurie.TopologicalEquivariant.Proofs.Setup
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval

/-!
# The realisation of a product with a simplex

The two projections identify the realisation of `K ⊗ Δ[n]` with the product of the realisation of
`K` and the topological simplex: this holds for `n = 0`, passes from `L` to `L ⊗ Δ[1]` by the case
of the interval, and `Δ[n + 1]` is a retract of `Δ[n] ⊗ Δ[1]`.

## Main results

* `CobordismLurie.TopEq.exists_realisation_prod_map`: maps out of the product are natural families
  on its simplices.
* `CobordismLurie.TopEq.realisation_prod_surjective`: the product is covered by these simplices.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  CobordismProgram.Realization

noncomputable section

namespace CobordismLurie.TopEq

/-- The realisations of the two projections of a product. -/
def prodCoords (K L : SSet.{0}) : C(|K ⊗ L|, |K| × |L|) :=
  ((toTop.map (fst K L)).hom).prodMk (toTop.map (snd K L)).hom

/-- The realisations of the two projections have a continuous inverse. -/
def HasProdInverse (K L : SSet.{0}) : Prop :=
  ∃ ψ : C(|K| × |L|, |K ⊗ L|), (∀ p, prodCoords K L (ψ p) = p) ∧ ∀ q, ψ (prodCoords K L q) = q

/-- The realisation of a composite, at a point. -/
theorem toTop_map_comp_apply {A B C : SSet.{0}} (f : A ⟶ B) (g : B ⟶ C) (p : |A|) :
    toTop.map (f ≫ g) p = toTop.map g (toTop.map f p) := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- The coordinates pass to retracts. -/
theorem HasProdInverse.of_retract {K L L' : SSet.{0}} (h : HasProdInverse K L') (i : L ⟶ L')
    (r : L' ⟶ L) (hir : i ≫ r = 𝟙 L) : HasProdInverse K L := by
  obtain ⟨ψ, h₁, h₂⟩ := h
  refine ⟨((toTop.map (K ◁ r)).hom).comp
    (ψ.comp ((ContinuousMap.id _).prodMap (toTop.map i).hom)), fun p => ?_, fun q => ?_⟩
  · have e := h₁ (p.1, toTop.map i p.2)
    refine Prod.ext ?_ ?_
    · change toTop.map (fst K L) (toTop.map (K ◁ r) _) = p.1
      rw [← toTop_map_comp_apply, whiskerLeft_fst]
      exact congrArg Prod.fst e
    · change toTop.map (snd K L) (toTop.map (K ◁ r) _) = p.2
      rw [← toTop_map_comp_apply, whiskerLeft_snd, toTop_map_comp_apply]
      refine (congrArg (toTop.map r) (congrArg Prod.snd e)).trans ?_
      rw [← toTop_map_comp_apply, hir, CategoryTheory.Functor.map_id]
      rfl
  · have e : prodCoords K L' (toTop.map (K ◁ i) q) =
        ((toTop.map (fst K L) q), toTop.map i (toTop.map (snd K L) q)) := by
      refine Prod.ext ?_ ?_
      · change toTop.map (fst K L') (toTop.map (K ◁ i) q) = _
        rw [← toTop_map_comp_apply, whiskerLeft_fst]
      · change toTop.map (snd K L') (toTop.map (K ◁ i) q) = _
        rw [← toTop_map_comp_apply, whiskerLeft_snd, toTop_map_comp_apply]
    change toTop.map (K ◁ r) (ψ (toTop.map (fst K L) q, toTop.map i (toTop.map (snd K L) q))) = q
    rw [← e, h₂, ← toTop_map_comp_apply, ← MonoidalCategory.whiskerLeft_comp, hir,
      MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id]
    rfl

/-- The coordinates for a point. -/
theorem hasProdInverse_zero (K : SSet.{0}) : HasProdInverse K Δ[0] := by
  have : Subsingleton |(Δ[0] : SSet.{0})| := ⦋0⦌.toTopHomeo.toEquiv.subsingleton
  let j : K ⟶ K ⊗ Δ[0] := CartesianMonoidalCategory.lift (𝟙 K)
    (SSet.stdSimplex.isTerminalObj₀.from K)
  have hj : fst K Δ[0] ≫ j = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [j]) ?_
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨((toTop.map j).hom).comp ContinuousMap.fst, fun p => Prod.ext ?_ (Subsingleton.elim _ _),
    fun q => ?_⟩
  · change toTop.map (fst K Δ[0]) (toTop.map j p.1) = p.1
    rw [← toTop_map_comp_apply, CartesianMonoidalCategory.lift_fst, CategoryTheory.Functor.map_id]
    rfl
  · change toTop.map j (toTop.map (fst K Δ[0]) q) = q
    rw [← toTop_map_comp_apply, hj, CategoryTheory.Functor.map_id]
    rfl

/-- The coordinates for a product with an interval. -/
theorem HasProdInverse.tensor_interval {K L : SSet.{0}} (h : HasProdInverse K L) :
    HasProdInverse K (L ⊗ Δ[1]) := by
  obtain ⟨ψ, h₁, h₂⟩ := h
  let f : C(|K| × |L ⊗ Δ[1]|, |(K ⊗ L) ⊗ Δ[1]|) :=
    ((prodInterval (K ⊗ L)).symm : C(_, _)).comp
      ((ψ.comp ((ContinuousMap.id _).prodMap (base L))).prodMk
        ((height L).comp ContinuousMap.snd))
  have hs : (α_ K L Δ[1]).hom ≫ snd K (L ⊗ Δ[1]) = snd K L ▷ Δ[1] := by
    ext m x <;> rfl
  have hf : (α_ K L Δ[1]).hom ≫ fst K (L ⊗ Δ[1]) = fst (K ⊗ L) Δ[1] ≫ fst K L := by
    ext m x; rfl
  refine ⟨((toTop.map (α_ K L Δ[1]).hom).hom).comp f, fun p => ?_, fun q => ?_⟩
  · have e := (prodInterval (K ⊗ L)).apply_symm_apply
      (ψ (p.1, base L p.2), height L p.2)
    have e₁ : base (K ⊗ L) (f p) = ψ (p.1, base L p.2) := congrArg Prod.fst e
    have e₂ : height (K ⊗ L) (f p) = height L p.2 := congrArg Prod.snd e
    refine Prod.ext ?_ ((prodInterval L).injective (Prod.ext ?_ ?_))
    · change toTop.map (fst K (L ⊗ Δ[1])) (toTop.map _ (f p)) = p.1
      rw [← toTop_map_comp_apply, hf, toTop_map_comp_apply]
      exact (congrArg (toTop.map (fst K L)) e₁).trans (congrArg Prod.fst (h₁ _))
    · change base L (toTop.map (snd K (L ⊗ Δ[1])) (toTop.map _ (f p))) = base L p.2
      rw [← toTop_map_comp_apply, hs, base_whiskerRight]
      exact (congrArg (toTop.map (snd K L)) e₁).trans (congrArg Prod.snd (h₁ _))
    · change height L (toTop.map (snd K (L ⊗ Δ[1])) (toTop.map _ (f p))) = height L p.2
      rw [← toTop_map_comp_apply, hs, height_whiskerRight]
      exact e₂
  · obtain ⟨r, rfl⟩ : ∃ r, toTop.map (α_ K L Δ[1]).hom r = q :=
      ⟨toTop.map (α_ K L Δ[1]).inv q, by
        rw [← toTop_map_comp_apply, Iso.inv_hom_id, CategoryTheory.Functor.map_id]; rfl⟩
    refine congrArg (toTop.map (α_ K L Δ[1]).hom) ?_
    refine (Homeomorph.symm_apply_eq _).2 (Prod.ext ?_ ?_)
    · change ψ (toTop.map (fst K (L ⊗ Δ[1])) (toTop.map _ r),
        base L (toTop.map (snd K (L ⊗ Δ[1])) (toTop.map _ r))) = base (K ⊗ L) r
      rw [← toTop_map_comp_apply, hf, ← toTop_map_comp_apply (g := snd K (L ⊗ Δ[1])), hs,
        base_whiskerRight, toTop_map_comp_apply]
      exact h₂ (base (K ⊗ L) r)
    · change height L (toTop.map (snd K (L ⊗ Δ[1])) (toTop.map _ r)) = height (K ⊗ L) r
      rw [← toTop_map_comp_apply, hs, height_whiskerRight]

/-- The map of `Δ[n + 1]` into `Δ[n] ⊗ Δ[1]` whose retraction is `simplexRetraction`. -/
def simplexSection (n : ℕ) : (Δ[n + 1] : SSet.{0}) ⟶ Δ[n] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.stdSimplex.map (SimplexCategory.σ (Fin.last n)))
    (SSet.stdSimplex.map (SimplexCategory.Hom.mk (a := ⦋n + 1⦌) (b := ⦋1⦌)
      ⟨fun k => if k = Fin.last (n + 1) then 1 else 0, fun a b hab => by
        dsimp only
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact absurd (le_antisymm (Fin.le_last _) (h₁ ▸ hab)) h₂
        · exact Fin.zero_le _
        · exact le_rfl⟩))

/-- The retraction of `Δ[n] ⊗ Δ[1]` onto `Δ[n + 1]`: the end of the interval goes to the last
vertex. -/
def simplexRetraction (n : ℕ) : (Δ[n] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[n + 1] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k => if (SSet.stdSimplex.objEquiv x.2).toOrderHom k = 1 then Fin.last (n + 1)
        else ((SSet.stdSimplex.objEquiv x.1).toOrderHom k).castSucc, fun a b hab => by
      have h2 := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hab
      dsimp only
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd (le_antisymm (Fin.le_last _) (le_of_eq_of_le h₁.symm h2)) h₂
      · exact Fin.le_last _
      · exact Fin.castSucc_le_castSucc_iff.2
          ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hab)⟩)
  naturality m m' θ := by ext x; rfl

/-- `Δ[n + 1]` is a retract of `Δ[n] ⊗ Δ[1]`. -/
theorem simplexSection_retraction (n : ℕ) : simplexSection n ≫ simplexRetraction n = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  refine SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
  change (if (if (SSet.stdSimplex.objEquiv x).toOrderHom k = Fin.last (n + 1) then (1 : Fin 2)
      else 0) = 1 then Fin.last (n + 1)
    else ((Fin.last n).predAbove ((SSet.stdSimplex.objEquiv x).toOrderHom k)).castSucc) =
      (SSet.stdSimplex.objEquiv x).toOrderHom k
  generalize (SSet.stdSimplex.objEquiv x).toOrderHom k = a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (Fin.castSucc_ne_last i), if_neg (by decide), Fin.predAbove_castSucc_of_le _ _
      (Fin.le_last i)]

/-- The coordinates for a simplex. -/
theorem hasProdInverse_stdSimplex (K : SSet.{0}) (n : ℕ) : HasProdInverse K Δ[n] := by
  induction n with
  | zero => exact hasProdInverse_zero K
  | succ m ih => exact ih.tensor_interval.of_retract _ _ (simplexSection_retraction m)

/-- The coordinates of a point of a characteristic map. -/
theorem prodCoords_simplex (K : SSet.{0}) (n : SimplexCategory) {c : SimplexCategoryᵒᵖ}
    (x : (K ⊗ SSet.stdSimplex.obj n).obj c) (z : Simplex c.unop.len) :
    ((prodCoords K (SSet.stdSimplex.obj n) (toTopSimplexMap (n := c.unop) x z)).1,
        n.toTopHomeo (prodCoords K (SSet.stdSimplex.obj n) (toTopSimplexMap (n := c.unop) x z)).2) =
      (toTopSimplexMap (n := c.unop) x.1 z, simplexMap (SSet.stdSimplex.objEquiv x.2) z) := by
  refine Prod.ext (toTop_map_toTopSimplexMap (fst K _) (n := c.unop) x z) ?_
  refine (congrArg n.toTopHomeo (toTop_map_toTopSimplexMap (snd K _) (n := c.unop) x z)).trans ?_
  have h := toTopHomeo_toTopSimplexMap.{0} (SSet.stdSimplex.objEquiv x.2) z
  rwa [Equiv.symm_apply_apply] at h

/-- Natural families on the simplices of `K × Δⁿ` are the continuous maps out of it. -/
theorem exists_realisation_prod_map (K : SSet.{0}) (n : SimplexCategoryᵒᵖ) {Z : Type}
    [TopologicalSpace Z]
    (F : ∀ (c : SimplexCategoryᵒᵖ), K.obj c → (n ⟶ c) → C(Simplex c.unop.len, Z))
    (hF : ∀ {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (x : K.obj c) (b : n ⟶ c) (z),
      F d (K.map θ x) (b ≫ θ) z = F c x b (simplexMap θ.unop z)) :
    ∃ h : C(SSet.toTop.obj K × Simplex n.unop.len, Z), ∀ c x b z,
      h (SSet.toTopSimplexMap x z, simplexMap b.unop z) = F c x b z := by
  obtain ⟨ψ, -, h₂⟩ := hasProdInverse_stdSimplex K n.unop.len
  let φ : K ⊗ SSet.stdSimplex.obj n.unop ⟶ TopCat.toSSet.obj (TopCat.of Z) :=
    { app := fun c => ↾fun x => ((TopCat.of Z).toSSetObjEquiv c).symm
        (F c x.1 (SSet.stdSimplex.objEquiv x.2).op)
      naturality := fun c d θ => by
        apply ConcreteCategory.hom_ext
        intro x
        apply ((TopCat.of Z).toSSetObjEquiv d).injective
        refine ContinuousMap.ext fun z => ?_
        refine Eq.trans ?_ (HigherCat.toSSet_map_apply (TopCat.of Z) θ _ z).symm
        refine (congrArg (fun k : C(Simplex d.unop.len, Z) => k z)
          (((TopCat.of Z).toSSetObjEquiv d).apply_symm_apply _)).trans (Eq.trans ?_
            (congrArg (fun k : C(Simplex c.unop.len, Z) => k (simplexMap θ.unop z))
              (((TopCat.of Z).toSSetObjEquiv c).apply_symm_apply _)).symm)
        exact hF θ x.1 (SSet.stdSimplex.objEquiv x.2).op z }
  let g := ((sSetTopAdj.homEquiv _ _).symm φ).hom
  refine ⟨g.comp (ψ.comp ((ContinuousMap.id _).prodMap (n.unop.toTopHomeo.symm : C(_, _)))),
    fun c x b z => ?_⟩
  let w : (K ⊗ SSet.stdSimplex.obj n.unop).obj c := (x, SSet.stdSimplex.objEquiv.symm b.unop)
  have hc := prodCoords_simplex K n.unop w z
  have e : (toTopSimplexMap (n := c.unop) x z,
      n.unop.toTopHomeo.symm (simplexMap b.unop z)) =
      prodCoords K (SSet.stdSimplex.obj n.unop) (toTopSimplexMap (n := c.unop) w z) := by
    refine Prod.ext (congrArg Prod.fst hc).symm ((Homeomorph.symm_apply_eq _).2 ?_)
    refine Eq.trans ?_ (congrArg Prod.snd hc).symm
    exact congrArg (fun k => simplexMap k z)
      ((SSet.stdSimplex.objEquiv.{0} (n := n.unop) (m := c)).apply_symm_apply b.unop).symm
  refine (congrArg (fun p => g (ψ p)) e).trans ((congrArg g (h₂ _)).trans ?_)
  have hφ := (sSetTopAdj.homEquiv _ _).apply_symm_apply φ
  rw [Adjunction.homEquiv_unit] at hφ
  refine (congrArg (fun f => (TopCat.of Z).toSSetObjEquiv c (f.app c w) z) hφ).trans ?_
  refine (congrArg (fun k : C(Simplex c.unop.len, Z) => k z)
    (((TopCat.of Z).toSSetObjEquiv c).apply_symm_apply _)).trans ?_
  exact congrArg (fun k : c.unop ⟶ n.unop => F c x k.op z)
    ((SSet.stdSimplex.objEquiv.{0} (n := n.unop) (m := c)).apply_symm_apply b.unop)

/-- Every point of `K × Δⁿ` lies on a simplex. -/
theorem realisation_prod_surjective (K : SSet.{0}) (n : SimplexCategoryᵒᵖ)
    (q : SSet.toTop.obj K × Simplex n.unop.len) :
    ∃ (c : SimplexCategoryᵒᵖ) (x : K.obj c) (b : n ⟶ c) (z : Simplex c.unop.len),
      (SSet.toTopSimplexMap x z, simplexMap b.unop z) = q := by
  obtain ⟨ψ, h₁, -⟩ := hasProdInverse_stdSimplex K n.unop.len
  obtain ⟨m, w, z, hw⟩ := exists_toTopSimplexMap_eq (ψ (q.1, n.unop.toTopHomeo.symm q.2))
  refine ⟨op m, w.1, (SSet.stdSimplex.objEquiv w.2).op, z, ?_⟩
  refine (prodCoords_simplex K n.unop (c := op m) w z).symm.trans ?_
  rw [hw, h₁]
  exact Prod.ext rfl (n.unop.toTopHomeo.apply_symm_apply q.2)

end CobordismLurie.TopEq
