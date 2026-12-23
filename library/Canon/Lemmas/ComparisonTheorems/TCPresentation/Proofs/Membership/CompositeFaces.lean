import Canon.Bridge.Proofs.HigherCat.Morita.DeltaTensors
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionVertex
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.LineFactorisations

/-!
# Composite algebras are detected on lines

Let an infinity-category with `n` compatible tensor products have good relative tensor products.
An algebra of shape `I` is composite once its restrictions along all maps from the lines
`([1], …, [1], [2], [1], …, [1])` to `I` are, and also once its restrictions along all maps from
`([2], …, [2])` to `I` are.

## Main results

* `ComparisonTheorems.TCPresentation.exists_transformation_of_isLeftExtended`
* `ComparisonTheorems.TCPresentation.isStablyComposite_of_subdivides`
* `ComparisonTheorems.TCPresentation.isComposite_of_lines`
* `ComparisonTheorems.TCPresentation.isComposite_of_triangles`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open Canon

namespace ComparisonTheorems.TCPresentation

section Transformation

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀]
  {G : D ⥤ I} {F : I ⥤ SSet.{u}}

/-- A left extended section maps to every section with the same values on the subcategory, by a
family over the interval which is constant there. -/
theorem exists_transformation_of_isLeftExtended (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (j : D₀ ⥤ D) [j.Full] [j.Faithful] {t s : NerveSection (nerveMap G) F}
    (ht : t.IsLeftExtended j)
    (h : ∀ {m} (x : (nerve D₀).obj m), t.app ((nerveMap j).app m x) =
      s.app ((nerveMap j).app m x)) :
    ∃ T : NerveSection (fst (nerve D) (Δ[1] : SSet.{0}) ≫ nerveMap G) F,
      T.atParam (SSet.stdSimplex.obj₀Equiv.symm 0) = t ∧
        T.atParam (SSet.stdSimplex.obj₀Equiv.symm 1) = s ∧
        ∀ {m} (x : (nerve D₀).obj m) (e : (Δ[1] : SSet.{0}).obj m),
          T.app (((nerveMap j).app m x, e) : (nerve D ⊗ (Δ[1] : SSet.{0})).obj m) =
            t.app ((nerveMap j).app m x) := by
  let Y : Option Bool → SSet.{0}
    | none => (Δ[1] : SSet.{0}) ⊗ nerve D₀
    | some _ => nerve D
  let φ : ∀ o, Y o ⟶ (Δ[1] : SSet.{0}) ⊗ nerve D
    | none => _ ◁ nerveMap j
    | some false => lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
    | some true => lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
  let r : ∀ o, NerveSection (φ o ≫ snd (Δ[1] : SSet.{0}) (nerve D) ≫ nerveMap G) F
    | none => (t.pullback (nerveMap j)).pullback (snd _ _)
    | some false => t
    | some true => s
  let v : Fin 2 → (Δ[1] : SSet.{0}) _⦋0⦌ := fun i => SSet.stdSimplex.obj₀Equiv.symm i
  have hv : ∀ (i : Fin 2) {m} (x : (nerve D).obj m) (l : Fin (m.unop.len + 1)),
      SSet.stdSimplex.asOrderHom ((SSet.const (v i) : nerve D ⟶ Δ[1]).app m x) l = i :=
    fun _ _ _ _ => rfl
  have hne : ∀ {m} (x x' : (nerve D).obj m), (SSet.const (v 0) : nerve D ⟶ Δ[1]).app m x ≠
      (SSet.const (v 1) : nerve D ⟶ Δ[1]).app m x' := fun x x' e => by
    have := (hv 0 x 0).symm.trans ((congrArg (fun z => SSet.stdSimplex.asOrderHom z 0) e).trans
      (hv 1 x' 0))
    exact absurd this (by decide)
  have hmem : ∀ (i : Fin 2) {m} (x : (nerve D).obj m),
      (SSet.const (v i) : nerve D ⟶ Δ[1]).app m x ∈ (∂Δ[1] : SSet.Subcomplex _).obj m :=
    fun i {m} x hs => by
      obtain ⟨l, hl⟩ := hs (1 - i)
      refine absurd ((hv i x l).symm.trans hl) ?_
      fin_cases i <;> decide
  have hh : ∀ {m} (x : (nerve D₀).obj m) (y : (nerve D).obj m), (nerveMap j).app m x = y →
      HEq (t.app ((nerveMap j).app m x)) (s.app y) := fun x y e =>
    (heq_of_eq (h x)).trans (NerveSection.app_congr_heq s e)
  obtain ⟨b, hb⟩ := NerveSection.exists_of_cover (p := snd (Δ[1] : SSet.{0}) (nerve D) ≫ nerveMap G)
    (F := F) φ (Q := ∂Δ[1].unionProd (SSet.Subcomplex.range (nerveMap j)))
    (fun o {m} y => match o, y with
      | none, y => Or.inl ⟨trivial, y.2, rfl⟩
      | some false, y => Or.inr ⟨hmem 0 y, trivial⟩
      | some true, y => Or.inr ⟨hmem 1 y, trivial⟩)
    (fun {m} z hz => by
      obtain ⟨-, w, hw⟩ | ⟨hz, -⟩ := hz
      · exact ⟨none, (z.1, w), Prod.ext rfl hw⟩
      · obtain h | h := SSet.eq_or_eq_of_mem_boundary_one hz
        · exact ⟨some false, z.2, Prod.ext (SSet.stdSimplex.ext _ _ fun i => (h i).symm) rfl⟩
        · exact ⟨some true, z.2, Prod.ext (SSet.stdSimplex.ext _ _ fun i => (h i).symm) rfl⟩)
    r (fun o o' {m} y y' e => match o, o', y, y', e with
      | none, none, y, y', e => NerveSection.app_congr_heq t (congrArg Prod.snd e :)
      | none, some false, y, y', e => NerveSection.app_congr_heq t (congrArg Prod.snd e :)
      | none, some true, y, y', e => hh y.2 y' (congrArg Prod.snd e :)
      | some false, none, y, y', e => NerveSection.app_congr_heq t (congrArg Prod.snd e :)
      | some true, none, y, y', e => (hh y'.2 y (congrArg Prod.snd e.symm :)).symm
      | some false, some false, y, y', e => NerveSection.app_congr_heq t (congrArg Prod.snd e :)
      | some false, some true, y, y', e => absurd (congrArg Prod.fst e :) (hne y y')
      | some true, some false, y, y', e => absurd (congrArg Prod.fst e :).symm (hne y' y)
      | some true, some true, y, y', e => NerveSection.app_congr_heq s (congrArg Prod.snd e :))
  obtain ⟨T, hT⟩ := NerveSection.exists_extension_simplex hF j Nat.zero_lt_one b t ht
    fun {k} x hx => by
      refine HEq.trans (heq_of_eq (hb (some false) x).symm)
        (NerveSection.app_congr_heq b (Subtype.ext (Prod.ext ?_ rfl)))
      exact SSet.stdSimplex.ext _ _ fun i => rfl
  have key : ∀ o {m} (y : (Y o).obj m), T.app ((φ o).app m y) = (r o).app y := fun o m y =>
    (hT ⟨_, _⟩).trans (hb o y)
  exact ⟨T.pullback (lift (snd _ _) (fst _ _)),
    NerveSection.ext (funext fun m => funext fun x => key (some false) x),
    NerveSection.ext (funext fun m => funext fun x => key (some true) x),
    fun x e => key none (e, x)⟩

end Transformation

section Faces

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {k : MultiSimplex n}

/-- A family over the interval has an equivalence as its value at an object. -/
abbrev InvertsAt (T : NerveSection (fst (nerve (Over k)ᵒᵖ) (Δ[1] : SSet.{0}) ≫
    nerveMap (Over.forget k).op) C.diagram) (ξ : Over k) : Prop :=
  NerveSection.InvertsPair T ((nerve (Over k)ᵒᵖ).σ 0 (ComposableArrows.mk₀ (op ξ)))
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

variable {T : NerveSection (fst (nerve (Over k)ᵒᵖ) (Δ[1] : SSet.{0}) ≫
    nerveMap (Over.forget k).op) C.diagram}

/-- A family from one algebra to another has an equivalence as its value at an object once it has
one at each of its cells. -/
theorem invertsAt_of_cells
    (h₀ : NerveSection.PreservesCocartesian (G := (Over.forget k).op)
      (T.atParam (SSet.stdSimplex.obj₀Equiv.symm 0)) (MultiSimplex.inert n))
    (h₁ : NerveSection.PreservesCocartesian (G := (Over.forget k).op)
      (T.atParam (SSet.stdSimplex.obj₀Equiv.symm 1)) (MultiSimplex.inert n)) (ξ : Over k)
    (h : ∀ c : MultiSimplex.Cell ξ.left,
      InvertsAt T (Over.mk (MultiSimplex.cellMap c ≫ ξ.hom))) : InvertsAt T ξ := by
  let b : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let X := nerve (Over k)ᵒᵖ
  refine C.isEquivalenceEdge_of_cells ξ.left fun c => ?_
  let f : Over.mk (MultiSimplex.cellMap c ≫ ξ.hom) ⟶ ξ := Over.homMk (MultiSimplex.cellMap c)
  let e : X _⦋1⦌ := ComposableArrows.mk₁ f.op
  have hc : MultiSimplex.inert n f.op.unop.left.op := MultiSimplex.isInert_cellMap c
  have e₀ : NerveSection.InvertsPair T e ((Δ[1] : SSet.{0}).σ 0 ((Δ[1] : SSet.{0}).δ 1 b)) :=
    NerveSection.InvertsPair.congr rfl
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
      (h₀ e (isStronglyCocartesian_forget_op _ _) hc)
  have e₁ : NerveSection.InvertsPair T e ((Δ[1] : SSet.{0}).σ 0 ((Δ[1] : SSet.{0}).δ 0 b)) :=
    NerveSection.InvertsPair.congr rfl
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
      (h₁ e (isStronglyCocartesian_forget_op _ _) hc)
  have hd : NerveSection.InvertsPair T e b :=
    (NerveSection.isEquivalenceEdge_diagonal_iff C.isQuasicategory e₀).2
      (NerveSection.InvertsPair.congr (congrArg (X.σ 0) (ComposableArrows.ext₀ rfl :
        ComposableArrows.mk₀ (op (Over.mk (MultiSimplex.cellMap c ≫ ξ.hom))) = X.δ 0 e)) rfl (h c))
  let z : (X ⊗ (Δ[1] : SSet.{0})) _⦋2⦌ := (X.σ 0 e, (Δ[1] : SSet.{0}).σ 1 b)
  have := C.isQuasicategory (NerveSection.chain (fst X (Δ[1] : SSet.{0}) ≫
    nerveMap (Over.forget k).op) z).right
  have hz₀ := (NerveSection.isEquivalenceEdge_face_iff T z 0).2 (NerveSection.InvertsPair.congr
    (X.δ_comp_σ_self_apply (i := 0) e).symm
    ((Δ[1] : SSet.{0}).δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl b).symm e₁)
  have hz₁ := (NerveSection.isEquivalenceEdge_face_iff T z 1).2 (NerveSection.InvertsPair.congr
    (X.δ_comp_σ_succ_apply (i := 0) e).symm ((Δ[1] : SSet.{0}).δ_comp_σ_self_apply (i := 1) b).symm
      hd)
  have hz₂ := (isEquivalenceEdge_triangle _ hz₀).2 hz₁
  have key : ∀ (y : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌) (_ : (X ⊗ (Δ[1] : SSet.{0})).δ 2 z = y)
      (a : (NerveSection.chain (fst X (Δ[1] : SSet.{0}) ≫ nerveMap (Over.forget k).op) y).right ⟶
        (NerveSection.chain (fst X (Δ[1] : SSet.{0}) ≫ nerveMap (Over.forget k).op) z).right)
      (_ : HEq a (NerveSection.lastHom (fst X (Δ[1] : SSet.{0}) ≫ nerveMap (Over.forget k).op)
        (SimplexCategory.δ 2).op z)),
      (C.diagram.map a).app _ (T.app y) = SimplicialObject.δ (C.diagram.obj _) 2 (T.app z) := by
    rintro y rfl a ha
    obtain rfl := eq_of_heq ha
    exact T.compat (SimplexCategory.δ 2).op z
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (key (X.σ 0 (ComposableArrows.mk₀ (op ξ)), b) (Prod.ext ?_ ?_)
      (MultiSimplex.cellMap c).op ?_).symm hz₂
  · exact (X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).trans
      (congrArg (X.σ 0) (ComposableArrows.ext₀ rfl))
  · exact (Δ[1] : SSet.{0}).δ_comp_σ_succ_apply (i := 1) b
  · exact heq_of_eq (Category.id_comp (MultiSimplex.cellMap c).op).symm

/-- A family over the interval between sections whose restrictions along `g` are composite has
equivalences as its values at the maps through `g` once it has them at the cellular ones. -/
theorem invertsAt_comp (hline : C.HasLineBarColimits) {l : MultiSimplex n} (g : l ⟶ k)
    (hT : ∀ i : Fin 2, NerveSection.IsStablyComposite (k := l)
      ((T.atParam (SSet.stdSimplex.obj₀Equiv.symm i)).pullback (nerveMap (Over.map g).op)))
    (h : ∀ ξ : Over l, MultiSimplex.IsCellular ξ.hom → InvertsAt T (Over.mk (ξ.hom ≫ g)))
    (ξ : Over l) : InvertsAt T (Over.mk (ξ.hom ≫ g)) := by
  let T' : NerveSection (fst (nerve (Over l)ᵒᵖ ⊗ SSet.stdSimplex.obj ⦋0⦌) (Δ[1] : SSet.{0}) ≫
      levelProjection l ⦋0⦌) C.diagram :=
    (T.restrictBase (nerveMap (Over.map g).op)).restrictBase (fst _ (SSet.stdSimplex.obj ⦋0⦌))
  have hP : ∀ b, IsStablyCompositeLevel (T'.atParam b) := fun b i => by
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
    exact hT b
  have : SSet.KanComplex (NerveSection.familySpace
      (nerveMap (MultiSimplex.cellularOver l).ι.op ▷ SSet.stdSimplex.obj ⦋0⦌ ≫
        fst _ _ ≫ nerveMap (Over.forget l).op) C.diagram
      (NerveSection.AtVertices NerveSection.IsCellularAlgebra ⦋0⦌
        (p := nerveMap ((MultiSimplex.cellularOver l).ι ⋙ Over.forget l).op))) :=
    kanComplex_cellularLevels C.isQuasicategory l (op ⦋0⦌)
  have := (MultiSimplex.cellularOver l).fullyFaithfulι.op.full
  have := (MultiSimplex.cellularOver l).fullyFaithfulι.op.faithful
  have hD := leftExtensionData_level (k := l) hline ⦋0⦌
  have hσ : ∀ {D : Type} [SmallCategory D] (F : D ⥤ (Over l)ᵒᵖ) (a : (nerve D) _⦋0⦌),
      (nerveMap (Over.map g).op).app (op ⦋1⦌) ((nerveMap F).app (op ⦋1⦌)
        ((nerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a)) =
      (nerve (Over k)ᵒᵖ).σ 0 (ComposableArrows.mk₀
        (op (Over.mk ((F.obj (ComposableArrows.left a)).unop.hom ≫ g)))) := fun F a => by
    rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
    exact congrArg ((nerve (Over k)ᵒᵖ).σ 0) (ComposableArrows.ext₀ rfl :
      (nerveMap (Over.map g).op).app (op ⦋0⦌) ((nerveMap F).app (op ⦋0⦌) a) =
        ComposableArrows.mk₀ (op (Over.mk ((F.obj (ComposableArrows.left a)).unop.hom ≫ g))))
  have hfam : NerveSection.IsFamily IsStablyCompositeLevel T' :=
    NerveSection.isFamily_of_leftExtended hD C.isQuasicategory (fun x y h => by
      obtain ⟨⟨x, _⟩⟩ := x
      obtain ⟨⟨y, _⟩⟩ := y
      obtain rfl : x = y := congrArg (fun z => z.unop) h
      rfl) T' hP ⟨fun b => hD.restrict _ (hP b), fun ⟨e, b⟩ ⟨a, ha⟩ => by
        obtain rfl := ha
        show NerveSection.InvertsPair T ((nerveMap (Over.map g).op).app (op ⦋1⦌)
          ((nerveMap (MultiSimplex.cellularOver l).ι.op).app (op ⦋1⦌)
            ((nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a.1))) b
        obtain rfl | ⟨i, rfl⟩ := NerveSection.interval_edge_cases b
        · exact NerveSection.InvertsPair.congr (hσ _ a.1).symm rfl
            (h _ (ComposableArrows.left a.1).unop.property)
        · exact NerveSection.isEquivalenceEdge_app_degenerate T
            (((nerveMap (Over.map g).op).app (op ⦋0⦌)
              ((nerveMap (MultiSimplex.cellularOver l).ι.op).app (op ⦋0⦌) a.1)),
                SSet.stdSimplex.const 1 i _)⟩
  refine NerveSection.InvertsPair.congr (hσ (𝟭 _) (ComposableArrows.mk₀ (op ξ))) rfl (hfam.2
    (((nerve (Over l)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ (op ξ)),
      (SSet.stdSimplex.obj ⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.const 0 0 _)), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    ⟨(ComposableArrows.mk₀ (op ξ), SSet.stdSimplex.const 0 0 _), rfl⟩)

/-- The total length of a map from the unit cell. -/
def cellLength (φ : MultiSimplex.one n ⟶ k) : ℕ :=
  ∑ i, (((φ i).toOrderHom 1 : ℕ) - (φ i).toOrderHom 0)

/-- A map `g` subdivides a map `φ` from the unit cell if `φ` is the image of the end points and the
cellular maps into the source of `g` give maps that are shorter than `φ`. -/
def Subdivides {l : MultiSimplex n} (g : l ⟶ k) (φ : MultiSimplex.one n ⟶ k) : Prop :=
  MultiSimplex.endsMap l ≫ g = φ ∧ ∀ ψ : MultiSimplex.one n ⟶ l, MultiSimplex.IsCellular ψ →
    cellLength (ψ ≫ g) < cellLength φ

/-- Let `a` be `[1]` or `[2]`.  An edge of a simplex is the image of the end points of `a` under a
map that gives no longer edges, and that gives shorter ones if `a` is `[2]` and the edge is longer
than `1`. -/
theorem exists_subdivision {m a : SimplexCategory} (f : ⦋1⦌ ⟶ m) (ha : a = ⦋1⦌ ∨ a = ⦋2⦌) :
    ∃ g : a ⟶ m, g.toOrderHom 0 = f.toOrderHom 0 ∧ g.toOrderHom (Fin.last _) = f.toOrderHom 1 ∧
      ∀ b c : Fin (a.len + 1), b ≤ c → (c : ℕ) ≤ b + 1 →
        (g.toOrderHom c : ℕ) - g.toOrderHom b ≤ (f.toOrderHom 1 : ℕ) - f.toOrderHom 0 ∧
          (a = ⦋2⦌ → (f.toOrderHom 0 : ℕ) + 1 < f.toOrderHom 1 →
            (g.toOrderHom c : ℕ) - g.toOrderHom b <
              (f.toOrderHom 1 : ℕ) - f.toOrderHom 0) := by
  obtain rfl | rfl := ha
  · exact ⟨f, rfl, rfl, fun b c _ _ => ⟨tsub_le_tsub (Fin.le_def.1 (f.toOrderHom.monotone
      (Fin.le_last c))) (Fin.le_def.1 (f.toOrderHom.monotone (Fin.zero_le b))),
        fun h => absurd (congrArg SimplexCategory.len h) (by decide)⟩⟩
  · have hle : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom 1 := f.toOrderHom.monotone (Fin.zero_le _)
    let d : Fin (m.len + 1) := ⟨min ((f.toOrderHom 0 : ℕ) + 1) (f.toOrderHom 1 : ℕ), by
      have := (f.toOrderHom 1).2
      omega⟩
    let g : ⦋2⦌ ⟶ m := SimplexCategory.mkOfLeComp (f.toOrderHom 0) d (f.toOrderHom 1)
      (Fin.le_def.2 (le_min (Nat.le_succ _) hle)) (Fin.le_def.2 (min_le_right _ _))
    refine ⟨g, rfl, rfl, fun (b c : Fin 3) hbc hcb => ?_⟩
    have h₀ : (g.toOrderHom 0 : ℕ) = f.toOrderHom 0 := rfl
    have h₁ : (g.toOrderHom 1 : ℕ) = min ((f.toOrderHom 0 : ℕ) + 1) (f.toOrderHom 1 : ℕ) := rfl
    have h₂ : (g.toOrderHom 2 : ℕ) = f.toOrderHom 1 := rfl
    fin_cases b <;> fin_cases c <;> simp_all <;> omega

/-- A map from the unit cell that is longer than `1` in the direction `j` is subdivided by a map
from every shape with the entries `[1]` and `[2]` that has the entry `[2]` at `j`. -/
theorem exists_subdivides {φ : MultiSimplex.one n ⟶ k} {l : MultiSimplex n}
    (hl : ∀ i, l i = ⦋1⦌ ∨ l i = ⦋2⦌) {j : Fin n} (hj : l j = ⦋2⦌)
    (hφ : ((φ j).toOrderHom 0 : ℕ) + 1 < (φ j).toOrderHom 1) : ∃ g : l ⟶ k, Subdivides g φ := by
  choose g h₀ h₁ h using fun i => exists_subdivision (φ i) (hl i)
  have hle (ψ : MultiSimplex.one n ⟶ l) (i : Fin n) : (ψ i).toOrderHom 0 ≤ (ψ i).toOrderHom 1 :=
    (ψ i).toOrderHom.monotone (Fin.zero_le _)
  refine ⟨g, funext fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_)),
    fun ψ hψ => Finset.sum_lt_sum (fun i _ => (h i _ _ (hle ψ i) (hψ i 0)).1)
      ⟨j, Finset.mem_univ _, (h j _ _ (hle ψ j) (hψ j 0)).2 hj hφ⟩⟩
  fin_cases x
  · exact h₀ i
  · exact h₁ i

/-- A map from the unit cell that is not cellular is longer than `1` in some direction. -/
theorem exists_lt_of_not_isCellular {φ : MultiSimplex.one n ⟶ k}
    (hφ : ¬ MultiSimplex.IsCellular φ) :
    ∃ j, ((φ j).toOrderHom 0 : ℕ) + 1 < (φ j).toOrderHom 1 := by
  simp only [MultiSimplex.IsCellular, not_forall, not_le] at hφ
  obtain ⟨i, j, hj⟩ := hφ
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨i, hj⟩

/-- **Composite algebras are detected on subdivisions.**  When bar constructions along lines have
tensor stable colimits an algebra is stably composite once its restriction along a subdivision of
each map that is not cellular is. -/
theorem isStablyComposite_of_subdivides (hline : C.HasLineBarColimits)
    {s : NerveSection (nerveMap (Over.forget k).op) C.diagram}
    (hs : s.PreservesCocartesian (MultiSimplex.inert n))
    (h : ∀ φ : MultiSimplex.one n ⟶ k, ¬ MultiSimplex.IsCellular φ →
      ∃ (l : MultiSimplex n) (g : l ⟶ k), Subdivides g φ ∧
        NerveSection.IsStablyComposite (k := l) (s.pullback (nerveMap (Over.map g).op))) :
    s.IsStablyComposite := by
  let j := (MultiSimplex.cellularOver k).ι.op
  have hcell : NerveSection.IsCellularAlgebra (k := k) (s.pullback (nerveMap j)) :=
    fun e _ he => hs (e ⋙ j) (isStronglyCocartesian_forget_op _ _) he
  obtain ⟨t, ht, hts⟩ := NerveSection.exists_leftExtension_cellular hline hcell
  have hts' : t.pullback (nerveMap j) = s.pullback (nerveMap j) :=
    NerveSection.ext (funext fun m => funext fun x => eq_of_heq (hts x))
  have htc : t.IsStablyComposite := ht.isStablyComposite hline (hts'.symm ▸ hcell)
  have := (MultiSimplex.cellularOver k).fullyFaithfulι.op.full
  have := (MultiSimplex.cellularOver k).fullyFaithfulι.op.faithful
  obtain ⟨T, hT₀, hT₁, hTc⟩ := exists_transformation_of_isLeftExtended C.isQuasicategory j ht
    (s := s) fun x => eq_of_heq (hts x)
  have halg₀ : NerveSection.PreservesCocartesian (G := (Over.forget k).op)
      (T.atParam (SSet.stdSimplex.obj₀Equiv.symm 0)) (MultiSimplex.inert n) := hT₀.symm ▸ htc.1
  have halg₁ : NerveSection.PreservesCocartesian (G := (Over.forget k).op)
      (T.atParam (SSet.stdSimplex.obj₀Equiv.symm 1)) (MultiSimplex.inert n) := hT₁.symm ▸ hs
  have cells : ∀ (N : ℕ) (φ : MultiSimplex.one n ⟶ k), cellLength φ < N →
      InvertsAt T (Over.mk φ) := by
    intro N
    induction N with
    | zero => exact fun φ hφ => absurd hφ (Nat.not_lt_zero _)
    | succ N ih =>
      intro φ hφ
      by_cases hc : MultiSimplex.IsCellular φ
      · refine NerveSection.InvertsPair.congr (e := (nerve (Over k)ᵒᵖ).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ (op (Over.mk φ)))) (by
            rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]; rfl)
          rfl ?_
        exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
          (hTc ((nerve (MultiSimplex.CellularOver k)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (ComposableArrows.mk₀ (op ⟨Over.mk φ, hc⟩)))
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
          (NerveSection.isEquivalenceEdge_app_degenerate t (ComposableArrows.mk₀ (op (Over.mk φ))))
      · obtain ⟨l, g, ⟨rfl, hg⟩, h⟩ := h φ hc
        refine invertsAt_comp hline g (fun i => ?_) (fun ξ hξ => ?_)
          (Over.mk (MultiSimplex.endsMap _))
        · fin_cases i
          · exact hT₀.symm ▸ htc.pullback g
          · exact hT₁.symm ▸ h
        · refine invertsAt_of_cells halg₀ halg₁ _ fun c => ih _ ?_
          exact (hg (MultiSimplex.cellMap c ≫ ξ.hom) (MultiSimplex.IsCellular.comp
            (fun i j => (MultiSimplex.isInert_cellMap c i j).le) hξ)).trans_le
              (Nat.lt_succ_iff.1 hφ)
  have all : ∀ ξ : Over k, InvertsAt T ξ := fun ξ =>
    invertsAt_of_cells halg₀ halg₁ ξ fun c => cells _ _ (Nat.lt_succ_self _)
  let T' : NerveSection (fst (nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj ⦋0⦌) (Δ[1] : SSet.{0}) ≫
      levelProjection k ⦋0⦌) C.diagram := T.restrictBase (fst _ (SSet.stdSimplex.obj ⦋0⦌))
  have key := isStablyCompositeLevel_invariant C.isQuasicategory T' (fun ⟨e, b⟩ ⟨a, ha⟩ => by
      obtain rfl := ha
      show NerveSection.InvertsPair T ((nerve (Over k)ᵒᵖ).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a.1) b
      obtain rfl | ⟨i, rfl⟩ := NerveSection.interval_edge_cases b
      · refine NerveSection.InvertsPair.congr ?_ rfl (all (ComposableArrows.left a.1).unop)
        rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
        exact congrArg ((nerve (Over k)ᵒᵖ).σ 0) (ComposableArrows.ext₀ rfl)
      · exact NerveSection.isEquivalenceEdge_app_degenerate T (a.1, SSet.stdSimplex.const 1 i _))
    (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 1)
    (fun i => show NerveSection.IsStablyComposite (k := k) (T.atParam _) from hT₀.symm ▸ htc)
    (SSet.stdSimplex.const 0 0 _)
  exact hT₁ ▸ key

end Faces

section Algebras

open CompositeAlgebra InfinityCat HigherCat.Bridge

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- **Composite algebras are detected on subdivisions.**  In an infinity-category with `n`
compatible tensor products and good relative tensor products an algebra of shape `I` is composite
once its restriction along a subdivision of each map from the unit cell that is not cellular is. -/
theorem isComposite_of_subdivides (hn : 1 ≤ n) (hp : IsDeltaMonoidal n p)
    (good : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj.{u} I) p M)
    (h : ∀ φ : MultiSimplex.one n ⟶ I, ¬ MultiSimplex.IsCellular φ →
      ∃ (l : Fin n → SimplexCategory) (g : l ⟶ I), Subdivides g φ ∧
        DeltaAlg.IsComposite p l ((NDelta.overFunctor.{u} n).map g ≫ M)) :
    DeltaAlg.IsComposite p I M := by
  let E := Rectification.enMonoidal hp
  obtain ⟨X, φ, ψ, hbase, tφ, tψ⟩ : ∃ (X : SSet.{u}) (φ : X ⟶ C) (ψ : X ⟶ relativeNerve E.diagram),
      φ ≫ p = ψ ≫ diagramBase E.diagram ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp φ ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp ψ := by
    obtain ⟨X, φ, ψ, hbase, tφ, tψ⟩ :=
      Rectification.exists_straighten_span hp.isCoCartesianFibration
    exact ⟨X, φ, ψ ≫ (reindexIso _).inv, hbase.trans (comp_reindexIso_inv_diagramBase _ ψ).symm,
      tφ, rlp_comp_reindexIso_inv _ tψ⟩
  have := isDeltaMonoidal_diagramBase E
  have hbar := hasBarColimits_enMonoidal (m := 0) hp good
  have hline := EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hn E hbar
  have hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase E.diagram) k r → HasGoodRelativeTensorProducts r :=
    fun k _ _ hr => (hasGoodRelativeTensorProducts_iff_hasBarColimits E k hr).2 (hbar k)
  have := E.isQuasicategory
  have := hp.isCoCartesianFibration.1
  have : SSet.InnerFibration (φ ≫ p) := (innerFibration_comp_iff_of_rlp tφ p).2 inferInstance
  have : SSet.InnerFibration (diagramBase E.diagram) := innerFibration_diagramBase E.isQuasicategory
  obtain ⟨L, rfl⟩ := exists_lift_over tφ M
  rw [← isDeltaAlg_comp_iff_of_rlp tφ, hbase, isDeltaAlg_comp_iff_of_rlp tψ] at hM
  have key : ∀ J (N : NDelta.over.{u} J ⟶ X), DeltaAlg.IsComposite p J (N ≫ φ) ↔
      DeltaAlg.IsComposite (diagramBase E.diagram) J (N ≫ ψ) := fun J N => by
    rw [← DeltaAlg.isComposite_comp_iff_of_rlp tφ, hbase, DeltaAlg.isComposite_comp_iff_of_rlp tψ]
  obtain ⟨s, hs⟩ := exists_section_of_over _ hM.1
  rw [key, ← hs]
  rw [← hs] at hM
  refine (DeltaAlg.isComposite_sectionAlg_iff s hgood).2 ((isStablyComposite_iff hline s).1
    (isStablyComposite_of_subdivides hline ((isDeltaAlg_sectionAlg_iff s).1 hM) fun φ hφ => ?_))
  obtain ⟨l, g, hφ, h⟩ := h φ hφ
  refine ⟨l, g, hφ, (isStablyComposite_iff hline _).2
    ((DeltaAlg.isComposite_sectionAlg_iff _ hgood).1 ?_)⟩
  have hg := (key _ ((NDelta.overFunctor.{u} n).map g ≫ L)).1 h
  refine (congrArg (DeltaAlg.IsComposite (diagramBase E.diagram) _) ?_).mp hg
  refine (Category.assoc _ _ _).trans
    ((congrArg ((NDelta.overFunctor.{u} n).map g ≫ ·) hs.symm).trans (Eq.symm ?_))
  refine ((congrArg ((overChainIso _).hom ≫ ·)
    (RelativeNerve.uliftMap_sectionEquiv s (nerveMap (Over.map g).op)).symm).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))
  exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The restriction of an algebra along a map of shapes is an algebra. -/
theorem isDeltaAlg_overFunctor_map_comp {I J : Fin n → SimplexCategory} {M : NDelta.over.{u} J ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj.{u} J) p M) (f : I ⟶ J) :
    IsDeltaAlg (NDelta.overProj.{u} I) p ((NDelta.overFunctor.{u} n).map f ≫ M) := by
  refine ⟨(Category.assoc _ _ _).trans (congrArg ((NDelta.overFunctor.{u} n).map f ≫ ·) hM.1),
    fun e _ he => ?_⟩
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine hM.2 _ ((congrArg (IsCoCartesianEdge (NDelta.overProj.{u} J))
    (CategoryTheory.nerveMap_app_mk₁ (Over.map ((DeltaN.lift.{u} n).map f)).op g)).mpr ?_) he
  exact isCoCartesianEdge_nerveMap_over_forget_op _ _

/-- **Composite algebras are detected on lines.**  In an infinity-category with `n` compatible
tensor products and good relative tensor products an algebra of shape `I` is composite once its
restrictions along all maps from the lines `([1], …, [1], [2], [1], …, [1])` to `I` are. -/
theorem isComposite_of_lines (hn : 1 ≤ n) (hp : IsDeltaMonoidal n p)
    (good : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj.{u} I) p M)
    (h : ∀ (j : Fin n) (g : lineShape j ⟶ I),
      DeltaAlg.IsComposite p _ ((NDelta.overFunctor.{u} n).map g ≫ M)) :
    DeltaAlg.IsComposite p I M :=
  isComposite_of_subdivides hn hp good hM fun φ hφ => by
    obtain ⟨j, hj⟩ := exists_lt_of_not_isCellular hφ
    obtain ⟨g, hg⟩ := exists_subdivides (l := lineShape j) (fun i => by
        obtain hi | hi := inclFactor_cases j i
        · exact .inr (congrArg (·.obj ⦋2⦌) hi)
        · exact .inl (congrArg (·.obj ⦋2⦌) hi))
      (congrArg (·.obj ⦋2⦌) (DeltaN.inclFactor_self j)) hj
    exact ⟨_, g, hg, h j g⟩

/-- **Composite algebras are detected on triangles.**  In an infinity-category with `n` compatible
tensor products and good relative tensor products an algebra of shape `I` is composite once its
restrictions along all maps from `([2], …, [2])` to `I` are. -/
theorem isComposite_of_triangles (hn : 1 ≤ n) (hp : IsDeltaMonoidal n p)
    (good : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj.{u} I) p M)
    (h : ∀ g : (fun _ => ⦋2⦌ : Fin n → SimplexCategory) ⟶ I,
      DeltaAlg.IsComposite p (fun _ => ⦋2⦌) ((NDelta.overFunctor.{u} n).map g ≫ M)) :
    DeltaAlg.IsComposite p I M :=
  isComposite_of_subdivides hn hp good hM fun _ hφ => by
    obtain ⟨j, hj⟩ := exists_lt_of_not_isCellular hφ
    obtain ⟨g, hg⟩ := exists_subdivides (l := fun _ => ⦋2⦌) (fun _ => .inr rfl) rfl hj
    exact ⟨_, g, hg, h g⟩

end Algebras

end ComparisonTheorems.TCPresentation
