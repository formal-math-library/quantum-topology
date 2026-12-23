/-
Replacing a labelled copy of a model ball inside a labelled system.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Replace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ReplaceOriented
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.VertexReading
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveValue

/-!
# Replacements in labelled systems

A ball with two systems whose colours are those of degrees on five places changes a labelled
system that contains a copy of the first, with these degrees, into a labelled system with the
same free faces and with maps in the ratio of the two drawings.

## Main results

* `DefectTQFT.ModelBall.exists_replace_labelled`: the new system, its labelling and its maps.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open scoped Manifold ContDiff

universe w' v

noncomputable section

namespace DefectTQFT.ModelBall

open SurgeryHQFT TetraSystem

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface} {l m : ℕ}
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {D : k}

/-- **A replacement in a labelled system.** -/
theorem exists_replace_labelled (Z : RTTheory k θ D) (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (M : ModelBall (γ.component 1).FullSubcategory Bool l) [ContractibleSpace M.space]
    {miss : ∀ i, Fin (M.system i).card → Fin 5} (hM : M.VertexReading miss)
    {g : Fin 5 → Fin 5 → G} (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)
    (hobj : ∀ i t j, (M.data i).obj (t, j) = faceColour c
      (fun a b => g ((miss i t).succAbove a) ((miss i t).succAbove b))
      (fun _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
        (Fin.strictMono_succAbove _ hbd)) j)
    (hcoupon : ∀ i t, Arrow.mk ((M.data i).coupon t) = Arrow.mk (tetraCoupon c N hN
      (fun a b => g ((miss i t).succAbove a) ((miss i t).succAbove b))
      (fun _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
        (Fin.strictMono_succAbove _ hbd)) ((M.system i).positive t)))
    {r₀ r₁ : k}
    (hrel : r₁ • (M.drawing true).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top =
      r₀ • (M.drawing false).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hT : T.IsOriented V.orientation) (L : Labelling G T) (embed : C(M.space, V.carrier))
    (inner₀ : Fin (M.system false).card ↪ Fin T.card) (outside₀ : Fin m ↪ Fin T.card)
    (range_outside : range outside₀ = (range inner₀)ᶜ)
    (cell_inner : ∀ t y, T.cell (inner₀ t) y = embed ((M.system false).cell t y))
    (positive_inner : ∀ t, T.positive (inner₀ t) = (M.system false).positive t)
    (hint : ∀ x y : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → embed x = embed y → x = y)
    (hoff : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      ∀ o y, T.cell (outside₀ o) y ≠ embed x)
    (hB : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      embed x ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hdeg : ∀ t a b, a < b → L.deg (inner₀ t) a b =
      g ((miss false t).succAbove a) ((miss false t).succAbove b)) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (L' : Labelling G T')
      (inner : Fin (M.system true).card ↪ Fin T'.card) (outside : Fin m ↪ Fin T'.card),
      range outside = (range inner)ᶜ ∧
      (∀ t y, T'.cell (inner t) y = embed ((M.system true).cell t y)) ∧
      (∀ t, T'.positive (inner t) = (M.system true).positive t) ∧
      (∀ o, T'.cell (outside o) = T.cell (outside₀ o)) ∧
      (∀ o, T'.positive (outside o) = T.positive (outside₀ o)) ∧
      (∀ t a b, a < b → L'.deg (inner t) a b =
        g ((miss true t).succAbove a) ((miss true t).succAbove b)) ∧
      (∀ o, L'.deg (outside o) = L.deg (outside₀ o)) ∧ T'.IsOriented V.orientation ∧
      (IsValueData V (L'.data c N hN) ↔ IsValueData V (L.data c N hN)) ∧
      (IsValueData V (L.data c N hN) → ∀ n, ∃ f f', (L.data c N hN).IsGraphMap Z.map n f ∧
        (L'.data c N hN).IsGraphMap Z.map n f' ∧ r₁ • f' = r₀ • f) := by
  classical
  obtain ⟨T', inner, outside, hr, hci, hpi, hco, hpo⟩ := M.exists_replace T embed false true
    inner₀ outside₀ range_outside cell_inner positive_inner hint hoff hB
  have hor : T'.IsOriented V.orientation := M.isOriented_of_replace hT embed range_outside hr
    cell_inner hci positive_inner hpi hco hpo
  let system : Bool → TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)
    | false => T
    | true => T'
  let ins : ∀ i, Fin (M.system i).card ↪ Fin (system i).card
    | false => inner₀
    | true => inner
  let outs : ∀ i, Fin m ↪ Fin (system i).card
    | false => outside₀
    | true => outside
  have hrs : ∀ i, range (outs i) = (range (ins i))ᶜ
    | false => range_outside
    | true => hr
  have hcs : ∀ i t y, (system i).cell (ins i t) y = embed ((M.system i).cell t y)
    | false => cell_inner
    | true => hci
  have hcos : ∀ i i' x, (system i).cell (outs i x) = (system i').cell (outs i' x) := by
    rintro (_ | _) (_ | _) x <;> first | rfl | exact (hco x).symm | exact hco x
  -- the labelling of the new system
  let deg : Fin T'.card → Fin 4 → Fin 4 → G := fun t a b =>
    if h : t ∈ range inner then g ((miss true h.choose).succAbove a) ((miss true h.choose).succAbove b)
    else L.deg (outside₀ (hr.symm.subset h).choose) a b
  have hdi : ∀ t a b, deg (inner t) a b =
      g ((miss true t).succAbove a) ((miss true t).succAbove b) := fun t a b => by
    simp only [deg, dif_pos (mem_range_self t)]
    rw [inner.injective (mem_range_self (f := inner) t).choose_spec]
  have hdo : ∀ o, deg (outside o) = L.deg (outside₀ o) := fun o => by
    have h : outside o ∉ range inner := hr.subset ⟨o, rfl⟩
    funext a b
    simp only [deg, dif_neg h]
    rw [outside.injective (hr.symm.subset h).choose_spec]
  have htrans : ∀ t a b d, a < b → b < d → deg t a d = deg t a b * deg t b d := by
    intro t a b d hab hbd
    by_cases h : t ∈ range inner
    · obtain ⟨s, rfl⟩ := h
      simp only [hdi]
      exact hg _ _ _ (Fin.strictMono_succAbove _ hab) (Fin.strictMono_succAbove _ hbd)
    · obtain ⟨o, rfl⟩ := hr.symm.subset h
      simp only [hdo]
      exact L.trans _ a b d hab hbd
  have hside : ∀ x (p q : Fin 3), p < q →
      deg (M.placeFace true inner outside x).1 ((M.placeFace true inner outside x).2.succAbove p)
          ((M.placeFace true inner outside x).2.succAbove q) =
        L.deg (M.placeFace false inner₀ outside₀ x).1
          ((M.placeFace false inner₀ outside₀ x).2.succAbove p)
          ((M.placeFace false inner₀ outside₀ x).2.succAbove q) := by
    rintro (κ | x) p q hpq
    · simp only [placeFace, Sum.elim_inl, hdi, hdeg _ _ _ (Fin.strictMono_succAbove _ hpq),
        hM.outer true false κ]
    · simp only [placeFace, Sum.elim_inr, hdo]
  have hglue := fun i x => M.mate_placeFace system embed ins outs hrs hcs hcos false i x
  let L' : Labelling G T' :=
    { deg := deg
      trans := htrans
      agree := fun a b hab p q hpq => by
        rcases M.exists_placeFace_or_inner system ins outs hrs true a with
          ⟨x, rfl⟩ | ⟨a', b', hb', rfl⟩
        · rw [show T'.mate (M.placeFace true (ins true) (outs true) x) = _ from hglue true x] at hab
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hab
          have h₀ : T.mate (M.placeFace false inner₀ outside₀ x) =
              some (M.placeFace false inner₀ outside₀ y) :=
            (hglue false x).trans (by rw [hy]; rfl)
          exact (hside x p q hpq).trans ((L.agree _ _ h₀ p q hpq).trans (hside y p q hpq).symm)
        · have h := M.mate_inner_of_cells system embed ins hcs true a' b' hb'
          obtain rfl := Option.some.inj (hab.symm.trans h)
          show deg (inner a'.1) _ _ = deg (inner b'.1) _ _
          simp only [hdi, hM.glued true a' b' hb'] }
  let P : M.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m :=
    Placement.ofCells M system embed ins outs hrs hcs hcos false
      (fun x hx y _ e => hint x y hx e) hB
      (fun | false => positive_inner | true => hpi)
      (by rintro (_ | _) (_ | _) x <;> first | rfl | exact (hpo x).symm | exact hpo x)
      (fun | false => L.data c N hN | true => L'.data c N hN)
      (by
        rintro (_ | _) t j <;> refine Eq.trans ?_ (hobj _ t j).symm
        · exact faceColour_congr c (L.trans (inner₀ t)) _ (fun a b hab => hdeg t a b hab) j
        · exact faceColour_congr c (L'.trans (inner t)) _ (fun a b _ => hdi t a b) j)
      (by
        rintro (_ | _) t <;> refine Eq.trans ?_ (hcoupon _ t).symm
        · exact tetraCoupon_congr c N hN (L.trans (inner₀ t)) _ (positive_inner t)
            fun a b hab => hdeg t a b hab
        · exact tetraCoupon_congr c N hN (L'.trans (inner t)) _ (hpi t) fun a b _ => hdi t a b)
      (by
        rintro (_ | _) (_ | _) x j
        · rfl
        · exact faceColour_congr c (L.trans (outside₀ x)) (L'.trans (outside x))
            (fun a b _ => congrFun (congrFun (hdo x).symm a) b) j
        · exact faceColour_congr c (L'.trans (outside x)) (L.trans (outside₀ x))
            (fun a b _ => congrFun (congrFun (hdo x) a) b) j
        · rfl)
      (by
        rintro (_ | _) (_ | _) x
        · rfl
        · exact tetraCoupon_congr c N hN (L.trans (outside₀ x)) (L'.trans (outside x)) (hpo x).symm
            fun a b _ => congrFun (congrFun (hdo x).symm a) b
        · exact tetraCoupon_congr c N hN (L'.trans (outside x)) (L.trans (outside₀ x)) (hpo x)
            fun a b _ => congrFun (congrFun (hdo x) a) b
        · rfl)
  refine ⟨T', L', inner, outside, hr, hci, hpi, hco, hpo, fun t a b _ => hdi t a b, hdo, hor,
    ⟨fun hv => P.isValueData (i := true) hv false, fun hv => P.isValueData (i := false) hv true⟩,
    fun hv n => ?_⟩
  obtain ⟨f, hf, hsum⟩ := P.exists_isGraphMap_relation Z hθ hD (fun i => bif i then r₁ else -r₀)
    (by rw [Fintype.sum_bool]; simp [hrel])
    (fun | false => hT | true => hor) (i₀ := false) hv n
  refine ⟨f false, f true, hf false, hf true, ?_⟩
  rw [Fintype.sum_bool] at hsum
  simpa [add_neg_eq_zero] using hsum

end DefectTQFT.ModelBall

end
