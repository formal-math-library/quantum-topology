import Canon.AlgebraicTopology.HomotopyColimit.Basic.Widening.CheckHocolimRealization

universe v u

namespace HocolimTerminal

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HocolimComparison

/-- The one object of `Discrete PUnit`. -/
abbrev pt : Discrete PUnit.{v + 1} := ⟨PUnit.unit⟩

/-- The weight of the bar-formula model at the one object is a point: `N((∗↓∗)ᵒᵖ)` is `Δ[0]`. -/
theorem weight_subsingleton :
    Subsingleton ((weight.{v, u} (Discrete PUnit.{v + 1})).obj (op pt)) := by
  let N := SSet.uliftFunctor.{u, v}.obj (nerve.{v, v} (Under pt.{v})ᵒᵖ)
  let c₀ : ComposableArrows (Under pt.{v})ᵒᵖ 0 := ComposableArrows.mk₀ (op (Under.mk (𝟙 pt)))
  let f : N ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from N
  let g : Δ[0] ⟶ N := SSet.yonedaEquiv.symm (ULift.up c₀)
  let e : N ≅ Δ[0] :=
    { hom := f
      inv := g
      hom_inv_id := by
        ext n x
        exact ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl))
      inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  let e' : SSet.toTop.obj N ≅ SimplexCategory.toTop.{max v u}.obj ⦋0⦌ :=
    SSet.toTop.mapIso e ≪≫ SSet.toTopSimplex.app ⦋0⦌
  exact ⟨fun a b ↦ (TopCat.homeoOfIso e').injective (Subsingleton.elim _ _)⟩

variable (D : Discrete PUnit.{v + 1} ⥤ TopCat.{max v u})

/-- A map of the one-object category acts as the identity under `D`. -/
theorem map_apply_eq (g : pt.{v} ⟶ pt) (x : D.obj pt) : D.map g x = x := by
  have hg : g = 𝟙 pt := by
    obtain ⟨⟨h⟩⟩ := g
    rfl
  subst hg
  exact ConcreteCategory.congr_hom (D.map_id pt) x

/-- The string of length `0` at the one object. -/
abbrev chain₀ : ComposableArrows (AsSmall.{u} (Discrete PUnit.{v + 1}))ᵒᵖ 0 :=
  ComposableArrows.mk₀ (op (AsSmall.up.obj pt))

/-- Over the one-object category there is one string of each length. -/
theorem chain_eq {n : ℕ} (d d' : ComposableArrows (AsSmall.{u} (Discrete PUnit.{v + 1}))ᵒᵖ n) :
    d = d' := by
  have hs : ∀ (a b : (AsSmall.{u} (Discrete PUnit.{v + 1}))ᵒᵖ) (f f' : a ⟶ b), f = f' :=
    fun _ _ f f' ↦ Quiver.Hom.unop_inj (ULift.ext _ _ (Subsingleton.elim _ _))
  fapply CategoryTheory.Functor.ext
  · intro k
    exact (show d.obj k = op (AsSmall.up.obj pt) from rfl).trans
      (show op (AsSmall.up.obj pt) = d'.obj k from rfl)
  · intro k k' f
    exact hs _ _ _ _

/-- A point of the weight at the one object. -/
noncomputable def weightPoint : (weight.{v, u} (Discrete PUnit.{v + 1})).obj (op pt) :=
  summandPoint ⦋0⦌ chain₀.{v, u} default

/-- The map `hocolim D → D(∗)` of the bar-formula model over the one-object category: the first
projection on the one summand. -/
noncomputable def hocolimToPt : coend (barDiagram.{v, u} D) ⟶ D.obj pt :=
  coend.desc (F := barDiagram.{v, u} D) (fun j ↦ fst (D.obj j) _) (fun i j g ↦ by
    rcases i with ⟨⟨⟩⟩
    rcases j with ⟨⟨⟩⟩
    change (D.obj pt ◁ (weight.{v, u} _).map g.op) ≫ fst _ _ = (D.map g ▷ _) ≫ fst _ _
    rw [whiskerLeft_fst, whiskerRight_fst, show D.map g = 𝟙 _ from D.map_id _,
      Category.comp_id])

/-- `hocolimToPt` on the summand at `j` is the first projection. -/
theorem ι_hocolimToPt (j : Discrete PUnit.{v + 1}) :
    coend.ι (barDiagram.{v, u} D) j ≫ hocolimToPt D = fst (D.obj j) _ :=
  coend.ι_desc _ _ j

/-- The map `D(∗) → hocolim D`: `x ↦ [x, w]` for the one point `w` of the weight. -/
noncomputable def ptToHocolim : D.obj pt ⟶ coend (barDiagram.{v, u} D) :=
  lift (𝟙 _) (TopCat.const weightPoint.{v, u}) ≫ coend.ι (barDiagram.{v, u} D) pt

/-- The bar-formula model over the one-object category is homeomorphic to `D(∗)`. -/
noncomputable def hocolimIso : coend (barDiagram.{v, u} D) ≅ D.obj pt where
  hom := hocolimToPt D
  inv := ptToHocolim D
  hom_inv_id := coend.hom_ext fun j ↦ by
    have := weight_subsingleton.{v, u}
    rcases j with ⟨⟨⟩⟩
    rw [← Category.assoc, ι_hocolimToPt, Category.comp_id]
    ext ⟨x, w⟩
    exact congrArg (fun w ↦ (coend.ι (barDiagram.{v, u} D) pt) (x, w)) (Subsingleton.elim _ _)
  inv_hom_id := by
    rw [ptToHocolim, Category.assoc, ι_hocolimToPt, lift_fst]

/-- The coend diagram `([m], [n]) ↦ srep(D)_m × Δⁿ` whose coend is `hocolimRealization D`. -/
noncomputable abbrev realDiagram :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{max v u} :=
  (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (srep.{v, u} D)

/-- The map `|srep D| → D(∗)` over the one-object category: the first projection on every
summand `D(∗) × Δⁿ`. -/
noncomputable def realizationToPt : coend (realDiagram.{v, u} D) ⟶ D.obj pt :=
  coend.desc (fun n ↦ sigmaTensorDesc (summand.{v, u} D n) _ (D.obj pt) (fun _ ↦ fst _ _))
    (fun a b g ↦ sigmaTensor_hom_ext (summand.{v, u} D b) _ _ fun d ↦ by
      ext ⟨x, t⟩
      have h1 := ConcreteCategory.congr_hom (ι_srep_map.{v, u} D g d) x
      have h2 := ConcreteCategory.congr_hom (sigmaTensorDesc_ι (summand.{v, u} D a)
        (SimplexCategory.toTop.{max v u}.obj a) (D.obj pt) (fun _ ↦ fst _ _) (pull g d))
        (D.map (lastMap g d) x, t)
      have h3 := ConcreteCategory.congr_hom (sigmaTensorDesc_ι (summand.{v, u} D b)
        (SimplexCategory.toTop.{max v u}.obj b) (D.obj pt) (fun _ ↦ fst _ _) d)
        (x, SimplexCategory.toTop.map g t)
      exact (congrArg (fun y ↦ sigmaTensorDesc (summand.{v, u} D a)
        (SimplexCategory.toTop.{max v u}.obj a) (D.obj pt) (fun _ ↦ fst _ _) (y, t)) h1).trans
        (h2.trans ((map_apply_eq D (lastMap g d) x).trans h3.symm)))

/-- `realizationToPt` on the summand of level `n` is `sigmaTensorDesc` of the projections. -/
theorem ι_realizationToPt (n : SimplexCategory) :
    coend.ι (realDiagram.{v, u} D) n ≫ realizationToPt D =
      sigmaTensorDesc (summand.{v, u} D n) _ (D.obj pt) (fun _ ↦ fst _ _) :=
  coend.ι_desc _ _ n

/-- The map `D(∗) → |srep D|`: `x ↦ [x, ∗]` on the summand `D(∗) × Δ⁰` of the string of length
`0`. -/
noncomputable def ptToRealization : D.obj pt ⟶ coend (realDiagram.{v, u} D) :=
  lift (𝟙 _) (TopCat.const (default : SimplexCategory.toTop.{max v u}.obj ⦋0⦌)) ≫
    (Sigma.ι (summand.{v, u} D ⦋0⦌) chain₀.{v, u} ▷ SimplexCategory.toTop.{max v u}.obj ⦋0⦌) ≫
      coend.ι (realDiagram.{v, u} D) ⦋0⦌

/-- The realization form over the one-object category is homeomorphic to `D(∗)`. -/
noncomputable def realizationIso : coend (realDiagram.{v, u} D) ≅ D.obj pt where
  hom := realizationToPt D
  inv := ptToRealization D
  hom_inv_id := coend.hom_ext fun n ↦ sigmaTensor_hom_ext (summand.{v, u} D n) _ _ fun d ↦ by
    ext ⟨x, t⟩
    let s : n ⟶ ⦋0⦌ := SimplexCategory.const n ⦋0⦌ 0
    have hd : pull s chain₀.{v, u} = d := chain_eq _ _
    subst hd
    have hL : realizationToPt D ((coend.ι (realDiagram.{v, u} D) n)
        (Sigma.ι (summand.{v, u} D n) (pull s chain₀.{v, u}) x, t)) = x :=
      (ConcreteCategory.congr_hom (ι_realizationToPt D n) _).trans
        (ConcreteCategory.congr_hom (sigmaTensorDesc_ι (summand.{v, u} D n)
          (SimplexCategory.toTop.{max v u}.obj n) (D.obj pt) (fun _ ↦ fst _ _)
          (pull s chain₀.{v, u})) (x, t))
    have hc := ConcreteCategory.congr_hom (coend.condition (realDiagram.{v, u} D) s)
      (Sigma.ι (summand.{v, u} D ⦋0⦌) chain₀.{v, u} x, t)
    have h1 := ConcreteCategory.congr_hom (ι_srep_map.{v, u} D s chain₀.{v, u}) x
    have ht : SimplexCategory.toTop.{max v u}.map s t = default := Subsingleton.elim _ _
    exact (congrArg (ptToRealization D) hL).trans
      ((congrArg (fun w ↦ (coend.ι (realDiagram.{v, u} D) ⦋0⦌)
        (Sigma.ι (summand.{v, u} D ⦋0⦌) chain₀.{v, u} x, w)) ht.symm).trans
      (hc.symm.trans (congrArg (fun y ↦ (coend.ι (realDiagram.{v, u} D) n) (y, t))
        (h1.trans (congrArg (Sigma.ι (summand.{v, u} D n) (pull s chain₀.{v, u}))
          (map_apply_eq D (lastMap s chain₀.{v, u}) x))))))
  inv_hom_id := by
    ext x
    exact (ConcreteCategory.congr_hom (ι_realizationToPt D ⦋0⦌) _).trans
      (ConcreteCategory.congr_hom (sigmaTensorDesc_ι (summand.{v, u} D ⦋0⦌)
        (SimplexCategory.toTop.{max v u}.obj ⦋0⦌) (D.obj pt) (fun _ ↦ fst _ _) chain₀.{v, u})
        (x, default))

/-- Only the degenerate case: over the one-object category `Discrete PUnit`, both forms of the
homotopy colimit of `D` are homeomorphic to the value `D(∗)` (the realization form by projecting
every summand `D(∗) × Δⁿ` to `D(∗)`, the bar-formula model because the weight
`|N((∗↓∗)ᵒᵖ)|` is a point), and the comparison map `TopCat.hocolimRealizationToHocolim`
commutes with the two homeomorphisms. -/
theorem hocolimRealizationToHocolim_discretePUnit
    (D : Discrete PUnit.{v + 1} ⥤ TopCat.{max v u}) :
    ∃ (e₁ : TopCat.hocolimRealization.{v, u} D ≅ D.obj ⟨PUnit.unit⟩)
      (e₂ : TopCat.hocolim.{v, u} D ≅ D.obj ⟨PUnit.unit⟩),
      TopCat.hocolimRealizationToHocolim.{v, u} D ≫ e₂.hom = e₁.hom := by
  refine ⟨realizationIso D, hocolimIso D, ?_⟩
  refine coend.hom_ext (F := realDiagram.{v, u} D) fun n ↦ ?_
  refine sigmaTensor_hom_ext (summand.{v, u} D n) _ _ fun d ↦ ?_
  have hs := TopCat.hocolimRealizationToHocolim_summand.{v, u} D n d
  ext ⟨x, t⟩
  have hL : realizationToPt D ((coend.ι (realDiagram.{v, u} D) n)
      (Sigma.ι (summand.{v, u} D n) d x, t)) = x :=
    (ConcreteCategory.congr_hom (ι_realizationToPt D n) _).trans
      (ConcreteCategory.congr_hom (sigmaTensorDesc_ι (summand.{v, u} D n)
        (SimplexCategory.toTop.{max v u}.obj n) (D.obj pt) (fun _ ↦ fst _ _) d) (x, t))
  have h3 := ConcreteCategory.congr_hom hs (x, t)
  have h5 := ConcreteCategory.congr_hom
    (ι_hocolimToPt D (AsSmall.down.obj (d.obj (Fin.last n.len)).unop)) (x, summandPoint n d t)
  exact ((congrArg (hocolimToPt D) h3).trans h5).trans hL.symm

end HocolimTerminal
