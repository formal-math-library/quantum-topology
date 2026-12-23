import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.CobordismSingularities.LoopFibres
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentPushout
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopComparisonCell
import Canon.HigherCat.LoopGamma

/-!
# Maps out of looped cells are loopings

The coherent maps out of the pointed cells of multi-index `(1, …, 1, K)`, with `j` entries `1`
and the boundary in these directions at the unit, form a multi-simplicial space `cellMaps j` in
`K`, with a map `unitMaps j` from the maps out of the cells at `⟨0⟩`.  One more looped direction
glues two ends onto the cell, so the maps out of the bigger cell are the strict pullback along a
fibration that `relHom` replaces by a homotopy pullback.  Iterating, the maps out of the looped
cells are the closed cells, and hence the iterated looping at the unit.

## Main results

* `CobordismSingularities.LoopingLink.exists_looping_cospan`: the maps out of the looped cells
  and the iterated looping are joined by weak equivalences, over the cell.
* `CobordismSingularities.LoopingLink.exists_loopObjects_cospan`: the same for `loopObjects`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat
open CobordismSingularities.LoopFibres (toUnitCell hom_zero_ext not_looped_id)

noncomputable section

namespace CobordismSingularities.LoopingLink

variable {N : ℕ}

/-- The category of labels and multi-indices. -/
abbrev Ix (N : ℕ) := SegalGamma × (Fin N → SimplexCategory)ᵒᵖ

/-! ### The multi-indices with leading entries `1` -/

/-- The functor that puts `⦋1⦌` in front of a multi-index. -/
def consOne (M : ℕ) : (Fin M → SimplexCategory) ⥤ (Fin (M + 1) → SimplexCategory) :=
  Functor.prod' ((Functor.const _).obj ⦋1⦌) (𝟭 _) ⋙ consFunctor M

/-- The functor `K ↦ (1, …, 1, K)` with `j` entries `1`, into multi-indices of length `N`. -/
def slot : (j : ℕ) → {M : ℕ} → M + j = N → (Fin M → SimplexCategory) ⥤ (Fin N → SimplexCategory)
  | 0, M, h => Functor.pi' fun d =>
      Pi.eval (fun _ => SimplexCategory) (d.cast (h.symm.trans (Nat.add_zero M)))
  | j + 1, M, h => consOne M ⋙ slot j (M := M + 1) (by omega)

/-- In the other directions the entries and the maps are those given. -/
theorem slot_high : ∀ (j : ℕ) {M : ℕ} (h : M + j = N) (d : Fin N) (i : Fin M),
    d.val = j + i.val → ∀ {K K' : Fin M → SimplexCategory} (f : K ⟶ K'),
      ∃ (e : (slot j h).obj K d = K i) (e' : (slot j h).obj K' d = K' i),
        (slot j h).map f d = eqToHom e ≫ f i ≫ eqToHom e'.symm
  | 0, M, h, d, i, hi, K, K', f => by
    obtain rfl : i = d.cast (h.symm.trans (Nat.add_zero M)) := Fin.ext (by simp; omega)
    exact ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  | j + 1, M, h, d, i, hi, K, K', f =>
    slot_high j (M := M + 1) (by omega) d i.succ (by simp; omega) ((consOne M).map f)

/-- In the leading directions the entries are `⦋1⦌` and the maps are identities. -/
theorem slot_low : ∀ (j : ℕ) {M : ℕ} (h : M + j = N) (d : Fin N), d.val < j →
    ∀ {K K' : Fin M → SimplexCategory} (f : K ⟶ K'), (slot j h).obj K d = ⦋1⦌ ∧
      ∃ e : (slot j h).obj K d = (slot j h).obj K' d, (slot j h).map f d = eqToHom e
  | 0, _, _, _, hd, _, _, _ => absurd hd (Nat.not_lt_zero _)
  | j + 1, M, h, d, hd, K, K', f => by
    by_cases hd' : d.val < j
    · exact slot_low j (M := M + 1) (by omega) d hd' ((consOne M).map f)
    · obtain ⟨e, e', hf⟩ :=
        slot_high j (M := M + 1) (by omega) d 0 (by simp; omega) ((consOne M).map f)
      refine ⟨e, e.trans e'.symm, hf.trans ?_⟩
      show eqToHom e ≫ 𝟙 _ ≫ eqToHom e'.symm = eqToHom (e.trans e'.symm)
      rw [Category.id_comp]
      exact eqToHom_trans _ _

/-- A map equal to that of an equality of indices keeps the values. -/
theorem val_eqToHom {a b : SimplexCategory} (e : a = b) (x : Fin (a.len + 1)) :
    ((eqToHom e).toOrderHom x).val = x.val := by
  subst e
  rfl

/-- The maps of the leading directions keep the boundary and reflect it. -/
theorem mem_looped_slot_iff {j M : ℕ} (h : M + j = N) {K K' : Fin M → SimplexCategory}
    (f : K ⟶ K') ⦃l : Fin N → SimplexCategory⦄ (φ : l ⟶ (slot j h).obj K) :
    (UnitPart.looped j ((slot j h).obj K')).Mem (φ ≫ (slot j h).map f) ↔
      (UnitPart.looped j ((slot j h).obj K)).Mem φ := by
  refine exists_congr fun d => and_congr_right fun hd => ?_
  obtain ⟨-, e, hf⟩ := slot_low j h d hd f
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(φ d).toOrderHom 0, fun x => Fin.ext ?_⟩
    have hv : ∀ y, (((slot j h).map f d).toOrderHom y).val = y.val := fun y => by
      rw [hf]; exact val_eqToHom e y
    exact (hv _).symm.trans ((congrArg Fin.val ((ha x).trans (ha 0).symm)).trans (hv _))
  · rintro ⟨a, ha⟩
    exact ⟨((slot j h).map f d).toOrderHom a,
      fun x => congrArg ((slot j h).map f d).toOrderHom (ha x)⟩

/-! ### The maps out of the cells -/

/-- A pointed cell as a diagram of sets. -/
abbrev cellSet {c : Fin N → SimplexCategory} (B : UnitPart c) : Ix N ⥤ Type u :=
  pointedCell B ⋙ uliftFunctor.{u, 0}

/-- The part of the cells at which `j` directions are looped. -/
abbrev part (j : ℕ) {M : ℕ} (h : M + j = N) (K : Fin M → SimplexCategory) :=
  UnitPart.looped j ((slot j h).obj K)

/-- The map of looped cells given by a map of the other entries. -/
def cellMap (j : ℕ) {M : ℕ} (h : M + j = N) {K K' : Fin M → SimplexCategory} (f : K ⟶ K') :
    cellSet.{u} (part j h K) ⟶ cellSet.{u} (part j h K') :=
  Functor.whiskerRight (pointedCellMap ((slot j h).map f) (mem_looped_slot_iff h f))
    uliftFunctor.{u, 0}

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} N)

/-- The target as a diagram on labels and multi-indices. -/
abbrev diagram : Ix N ⥤ SSet.{u} := Functor.uncurry.obj C

/-- The coherent maps out of the cells with `j` looped directions. -/
def cellMaps (j : ℕ) {M : ℕ} (h : M + j = N) : NUpleSimplicialSpace.{u} M where
  obj K := coherentNat (cellSet.{u} (part j h K.unop) ⋙ discrete) (diagram C)
  map f := coherentNat.res (cellMap j h f.unop) (diagram C)
  map_id K := by
    refine Eq.trans ?_ (coherentNat.precomp_id _ _)
    refine congrArg (fun t => coherentNat.precomp t (diagram C)) ?_
    ext X Δ p
    refine congrArg ULift.up (Subtype.ext (Prod.ext ?_ rfl))
    show p.down.1.1 ≫ (slot j h).map (𝟙 _) = p.down.1.1
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  map_comp f g := by
    refine Eq.trans ?_ (coherentNat.precomp_comp _ _ _)
    refine congrArg (fun t => coherentNat.precomp t (diagram C)) ?_
    ext X Δ p
    refine congrArg ULift.up (Subtype.ext (Prod.ext ?_ rfl))
    show p.down.1.1 ≫ (slot j h).map (g.unop ≫ f.unop) = (p.down.1.1 ≫ _) ≫ _
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

/-- The coherent maps out of the cells at `⟨0⟩`. -/
def zeroMaps (j : ℕ) {M : ℕ} (h : M + j = N) : NUpleSimplicialSpace.{u} M :=
  (slot j h).op ⋙
    CategoryTheory.Prod.sectR (C := SegalGamma) (0 : ℕ) (Fin N → SimplexCategory)ᵒᵖ ⋙
      cobar (diagram C)

/-- The maps out of the cells at `⟨0⟩`, restricted to the looped cells. -/
def unitMaps (j : ℕ) {M : ℕ} (h : M + j = N) : zeroMaps C j h ⟶ cellMaps C j h where
  app K := coherentNat.res (toUnitCell (part j h K.unop)) (diagram C)
  naturality K K' f := by
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
    refine congrArg (fun t => coherentNat.precomp t (diagram C)) ?_
    ext X Δ p
    exact ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) rfl)

/-- The levels of the maps out of the cells are Kan complexes. -/
theorem kanComplex_cellMaps (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K)) (j : ℕ) {M : ℕ}
    (h : M + j = N) (K : (Fin M → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((cellMaps C j h).obj K) :=
  coherentNat.kanComplex_of_kanComplex fun d => kC d.1 d.2

/-- The levels of the maps out of the cells at `⟨0⟩` are Kan complexes. -/
theorem kanComplex_zeroMaps (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K)) (j : ℕ) {M : ℕ}
    (h : M + j = N) (K : (Fin M → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((zeroMaps C j h).obj K) :=
  coherentNat.kanComplex_of_kanComplex fun d => kC d.1 d.2

/-! ### Sums of two diagrams of sets -/

/-- The sum of two diagrams of sets. -/
def sumSet {D : Type} [SmallCategory D] (P Q : D ⥤ Type u) : D ⥤ Type u where
  obj X := P.obj X ⊕ Q.obj X
  map f := ↾Sum.map (P.map f) (Q.map f)
  map_id X := by ext (p | q) <;> simp
  map_comp f g := by ext (p | q) <;> simp

/-- The first summand. -/
def sumInl {D : Type} [SmallCategory D] (P Q : D ⥤ Type u) : P ⟶ sumSet P Q where
  app _ := ↾Sum.inl
  naturality _ _ _ := rfl

/-- The second summand. -/
def sumInr {D : Type} [SmallCategory D] (P Q : D ⥤ Type u) : Q ⟶ sumSet P Q where
  app _ := ↾Sum.inr
  naturality _ _ _ := rfl

/-- A map out of a sum. -/
def sumDesc {D : Type} [SmallCategory D] {P Q R : D ⥤ Type u} (a : P ⟶ R) (b : Q ⟶ R) :
    sumSet P Q ⟶ R where
  app X := ↾Sum.elim (a.app X) (b.app X)
  naturality X Y f := by
    ext (p | q)
    · exact NatTrans.naturality_apply a f p
    · exact NatTrans.naturality_apply b f q

/-- Restrictions compose. -/
theorem res_comp {D : Type} [SmallCategory D] {S T P : D ⥤ Type u} {a : S ⟶ T} {b : T ⟶ P}
    {c : S ⟶ P} (e : a ≫ b = c) (G : D ⥤ SSet.{u}) :
    coherentNat.res b G ≫ coherentNat.res a G = coherentNat.res c G := by
  subst e
  refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
  rw [← Functor.whiskerRight_comp]

/-- The first summand of a map out of a sum. -/
theorem sumInl_desc {D : Type} [SmallCategory D] {P Q R : D ⥤ Type u} (a : P ⟶ R) (b : Q ⟶ R) :
    sumInl P Q ≫ sumDesc a b = a := rfl

/-- The second summand of a map out of a sum. -/
theorem sumInr_desc {D : Type} [SmallCategory D] {P Q R : D ⥤ Type u} (a : P ⟶ R) (b : Q ⟶ R) :
    sumInr P Q ≫ sumDesc a b = b := rfl

/-- Coherent maps out of a sum are the pairs of maps out of the summands. -/
theorem isIso_lift_res_sum {D : Type} [SmallCategory D] (P Q : D ⥤ Type u) (G : D ⥤ SSet.{u}) :
    IsIso (lift (coherentNat.res (sumInl P Q) G) (coherentNat.res (sumInr P Q) G)) := by
  have : ∀ Δ, IsIso ((lift (coherentNat.res (sumInl P Q) G)
      (coherentNat.res (sumInr P Q) G)).app Δ) := fun Δ => by
    rw [isIso_iff_bijective]
    let T : Bool → D ⥤ Type u := fun b => bif b then Q else P
    let β : ∀ b, T b ⟶ sumSet P Q := fun b => match b with
      | false => sumInl P Q
      | true => sumInr P Q
    have glue : ∀ θ : ∀ b, (coherentNat (T b ⋙ discrete) G).obj Δ,
        ∃! χ, ∀ b, (coherentNat.res (β b) G).app Δ χ = θ b := fun θ =>
      coherentNat.existsUnique_of_cover β
        (fun d p => by
          rcases p with x | x
          exacts [⟨false, x, rfl⟩, ⟨true, x, rfl⟩]) θ
        fun i j m σ q x y r e => by
          cases i <;> cases j
          · obtain rfl : x = y := Sum.inl.inj e
            rfl
          · exact (Sum.inl_ne_inr e).elim
          · exact (Sum.inr_ne_inl e).elim
          · obtain rfl : x = y := Sum.inr.inj e
            rfl
    refine ⟨fun χ χ' e => ?_, fun z => ?_⟩
    · refine (glue fun b => (coherentNat.res (β b) G).app Δ χ).unique (fun _ => rfl) fun b => ?_
      cases b
      · exact (congrArg Prod.fst e).symm
      · exact (congrArg Prod.snd e).symm
    · obtain ⟨χ, hχ, -⟩ := glue fun b => match b with
        | false => z.1
        | true => z.2
      exact ⟨χ, Prod.ext (hχ false) (hχ true)⟩
  exact NatIso.isIso_of_isIso_app _

/-! ### One more looped direction -/

/-- The index condition with one direction fewer looped. -/
theorem stepEq {M j : ℕ} (h : M + (j + 1) = N) : (M + 1) + j = N := by omega

/-- The direction that is looped in this step. -/
abbrev newDir {M j : ℕ} (h : M + (j + 1) = N) : Fin N := ⟨j, by omega⟩

section Step

variable {M j : ℕ} (h : M + (j + 1) = N)

/-- The multi-index `(v, K)`. -/
abbrev headIndex (v : SimplexCategory) (K : Fin M → SimplexCategory) :
    Fin (M + 1) → SimplexCategory :=
  (consFunctor M).obj (v, K)

/-- The end `v` of the arrows over `K`. -/
abbrev endHom (v : Fin 2) (K : Fin M → SimplexCategory) :
    headIndex ⦋0⦌ K ⟶ headIndex ⦋1⦌ K :=
  (consFunctor M).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 K) :
    ((⦋0⦌, K) : SimplexCategory × (Fin M → SimplexCategory)) ⟶ (⦋1⦌, K))

/-- The inclusion of an end, away from the new direction, is a change of name. -/
theorem slot_endHom_ne (v : Fin 2) (K : Fin M → SimplexCategory) {d : Fin N}
    (hd : d ≠ newDir h) : ∃ e, (slot j (stepEq h)).map (endHom v K) d = eqToHom e := by
  rcases Nat.lt_or_ge d.val j with hd' | hd'
  · exact (slot_low j (stepEq h) d hd' (endHom v K)).2
  · have hne : d.val ≠ j := fun e => hd (Fin.ext e)
    have : d.val - j - 1 < M := by omega
    obtain ⟨e, e', hf⟩ := slot_high j (stepEq h) d (Fin.succ ⟨d.val - j - 1, this⟩)
      (by simp; omega) (endHom v K)
    refine ⟨e.trans e'.symm, hf.trans ?_⟩
    show eqToHom e ≫ 𝟙 _ ≫ eqToHom e'.symm = eqToHom (e.trans e'.symm)
    rw [Category.id_comp]
    exact eqToHom_trans _ _

/-- In the new direction the inclusion of the end `v` is constant at `v`. -/
theorem slot_endHom_self (v : Fin 2) (K : Fin M → SimplexCategory) (x) :
    (((slot j (stepEq h)).map (endHom v K) (newDir h)).toOrderHom x).val = v.val := by
  obtain ⟨e, e', hf⟩ := slot_high j (stepEq h) (newDir h) 0 (by simp) (endHom v K)
  rw [hf]
  exact (val_eqToHom e'.symm _).trans rfl

/-- A morphism into the arrows that is constant in the new direction passes through an end. -/
theorem exists_eq_comp_endHom (K : Fin M → SimplexCategory) {l : Fin N → SimplexCategory}
    (φ : l ⟶ (slot j (stepEq h)).obj (headIndex ⦋1⦌ K)) {a}
    (ha : ∀ x, (φ (newDir h)).toOrderHom x = a) :
    ∃ (v : Fin 2) (ψ : l ⟶ (slot j (stepEq h)).obj (headIndex ⦋0⦌ K)),
      ψ ≫ (slot j (stepEq h)).map (endHom v K) = φ := by
  obtain ⟨e, e', -⟩ := slot_high j (stepEq h) (newDir h) 0 (by simp) (endHom 0 K)
  have hv : a.val < 2 :=
    lt_of_lt_of_eq a.isLt (congrArg (fun t : SimplexCategory => t.len + 1) e')
  let v : Fin 2 := ⟨a.val, hv⟩
  refine ⟨v, fun d => if hd : d = newDir h then SimplexCategory.const _ _ 0
    else φ d ≫ eqToHom (slot_endHom_ne h v K hd).choose.symm, funext fun d => ?_⟩
  show _ ≫ (slot j (stepEq h)).map (endHom v K) d = φ d
  by_cases hd : d = newDir h
  · subst hd
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    exact (slot_endHom_self h v K _).trans (congrArg Fin.val (ha x)).symm
  · simp only [dif_neg hd]
    refine (congrArg (fun t => _ ≫ t) (slot_endHom_ne h v K hd).choose_spec).trans ?_
    simp

/-- The two ends are apart and each is a monomorphism. -/
theorem endHom_cancel {K : Fin M → SimplexCategory} {l : Fin N → SimplexCategory} {v w : Fin 2}
    {ψ ψ' : l ⟶ (slot j (stepEq h)).obj (headIndex ⦋0⦌ K)}
    (e : ψ ≫ (slot j (stepEq h)).map (endHom v K) = ψ' ≫ (slot j (stepEq h)).map (endHom w K)) :
    v = w ∧ ψ = ψ' := by
  have hx := congrArg (fun t : l ⟶ _ => ((t (newDir h)).toOrderHom 0).val) e
  have hvw : v = w := Fin.ext
    ((slot_endHom_self h v K _).symm.trans (hx.trans (slot_endHom_self h w K _)))
  subst hvw
  refine ⟨rfl, funext fun d => ?_⟩
  by_cases hd : d = newDir h
  · subst hd
    obtain ⟨e₀, -, -⟩ := slot_high j (stepEq h) (newDir h) 0 (by simp) (endHom v K)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    have hlt : ∀ y : Fin (((slot j (stepEq h)).obj (headIndex ⦋0⦌ K) (newDir h)).len + 1),
        y.val = 0 := fun y => Nat.lt_one_iff.1
      (lt_of_lt_of_eq y.isLt (congrArg (fun t : SimplexCategory => t.len + 1) e₀))
    exact (hlt _).trans (hlt _).symm
  · obtain ⟨e', he'⟩ := slot_endHom_ne h v K hd
    have := congrArg (fun t : l ⟶ _ => t d) e
    change ψ d ≫ _ = ψ' d ≫ _ at this
    rw [he'] at this
    exact (cancel_mono _).1 this

/-- The cell with one more looped direction, as an index, is the cell of arrows. -/
theorem mem_part_succ_iff (K : Fin M → SimplexCategory) ⦃l : Fin N → SimplexCategory⦄
    (φ : l ⟶ (slot j (stepEq h)).obj (headIndex ⦋1⦌ K)) :
    (part (j + 1) h K).Mem φ ↔ (part j (stepEq h) (headIndex ⦋1⦌ K)).Mem φ ∨
      ∃ a, ∀ x, (φ (newDir h)).toOrderHom x = a := by
  constructor
  · rintro ⟨d, hd, hc⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd' | hd'
    · exact Or.inl ⟨d, hd', hc⟩
    · obtain rfl : d = newDir h := Fin.ext hd'
      exact Or.inr hc
  · rintro (⟨d, hd, hc⟩ | hc)
    exacts [⟨d, Nat.lt_succ_of_lt hd, hc⟩, ⟨newDir h, Nat.lt_succ_self j, hc⟩]

/-- The image of an end lies in the boundary of the bigger cell. -/
theorem mem_part_succ_endHom (v : Fin 2) (K : Fin M → SimplexCategory)
    {l : Fin N → SimplexCategory} (ψ : l ⟶ (slot j (stepEq h)).obj (headIndex ⦋0⦌ K)) :
    (part (j + 1) h K).Mem (ψ ≫ (slot j (stepEq h)).map (endHom v K)) :=
  (mem_part_succ_iff h K _).2 (Or.inr
    ⟨((slot j (stepEq h)).map (endHom v K) (newDir h)).toOrderHom ((ψ (newDir h)).toOrderHom 0),
      fun _ => Fin.ext ((slot_endHom_self h v K _).trans (slot_endHom_self h v K _).symm)⟩)

open scoped Classical in
/-- The cell of the arrows onto the cell with one more looped direction. -/
def glueMap (K : Fin M → SimplexCategory) :
    cellSet.{u} (part j (stepEq h) (headIndex ⦋1⦌ K)) ⟶ cellSet.{u} (part (j + 1) h K) where
  app X := ↾fun p => ULift.up ⟨(p.down.1.1,
    if (part (j + 1) h K).Mem p.down.1.1 then 0 else p.down.1.2), fun hp => if_pos hp⟩
  naturality X Y f := by
    ext p
    obtain ⟨⟨⟨φ, i⟩, hi⟩⟩ := p
    refine congrArg ULift.up (Subtype.ext (Prod.ext rfl ?_))
    show (if (part (j + 1) h K).Mem (f.2.unop ≫ φ) then (0 : Fin (Nat.succ Y.1))
        else if (part j (stepEq h) _).Mem (f.2.unop ≫ φ) then 0 else f.1.hom.toFun i) =
      if (part (j + 1) h K).Mem (f.2.unop ≫ φ) then 0
        else f.1.hom.toFun (if (part (j + 1) h K).Mem φ then 0 else i)
    split_ifs with h₁ h₂ h₃ <;> try rfl
    all_goals first
      | exact absurd ((mem_part_succ_iff h K _).2 (Or.inl h₂)) h₁
      | exact absurd ((part (j + 1) h K).comp f.2.unop ‹_›) h₁

/-- An end at `⟨0⟩` into the cell with one more looped direction. -/
def unitEnd (v : Fin 2) (K : Fin M → SimplexCategory) :
    corepresented.{u} (((0 : ℕ), op ((slot j (stepEq h)).obj (headIndex ⦋0⦌ K))) : Ix N) ⟶
      cellSet.{u} (part (j + 1) h K) where
  app X := ↾fun p => ULift.up
    ⟨(p.down.2.unop ≫ (slot j (stepEq h)).map (endHom v K), 0), fun _ => rfl⟩
  naturality X Y f := by
    ext p
    refine congrArg ULift.up (Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_))
    classical
    exact (ite_eq_left_iff.2 fun _ => f.1.hom.map_point).symm

/-- The end, followed by the gluing, is the end at `⟨0⟩`. -/
theorem cellMap_endHom_glueMap (v : Fin 2) (K : Fin M → SimplexCategory) :
    cellMap.{u} j (stepEq h) (endHom v K) ≫ glueMap h K =
      toUnitCell (part j (stepEq h) (headIndex ⦋0⦌ K)) ≫ unitEnd h v K := by
  ext X p
  classical
  exact congrArg ULift.up (Subtype.ext (Prod.ext rfl
    (if_pos (mem_part_succ_endHom h v K p.down.1.1))))

/-- The source and target of the arrows, of the maps out of the cells. -/
abbrev cellEnds (K : Fin M → SimplexCategory) :=
  lift (coherentNat.res (cellMap j (stepEq h) (endHom 0 K)) (diagram C))
    (coherentNat.res (cellMap j (stepEq h) (endHom 1 K)) (diagram C))

/-- Maps out of the bigger cell are pairs of an arrow of maps out of the cells and two maps at
`⟨0⟩` with its ends. -/
theorem isPullback_step (K : Fin M → SimplexCategory) :
    IsPullback (coherentNat.res (glueMap h K) (diagram C))
      (lift (coherentNat.res (unitEnd h 0 K) (diagram C))
        (coherentNat.res (unitEnd h 1 K) (diagram C)))
      (cellEnds C h K)
      ((coherentNat.res (toUnitCell (part j (stepEq h) (headIndex ⦋0⦌ K))) (diagram C)) ⊗ₘ
        (coherentNat.res (toUnitCell (part j (stepEq h) (headIndex ⦋0⦌ K))) (diagram C))) := by
  let π := toUnitCell.{u} (part j (stepEq h) (headIndex ⦋0⦌ K))
  let P₀ := cellSet.{u} (part j (stepEq h) (headIndex ⦋0⦌ K))
  let Q₀ := corepresented.{u}
    (((0 : ℕ), op ((slot j (stepEq h)).obj (headIndex ⦋0⦌ K))) : Ix N)
  let α : sumSet P₀ P₀ ⟶ cellSet.{u} (part j (stepEq h) (headIndex ⦋1⦌ K)) :=
    sumDesc (cellMap j (stepEq h) (endHom 0 K)) (cellMap j (stepEq h) (endHom 1 K))
  let π₂ : sumSet P₀ P₀ ⟶ sumSet Q₀ Q₀ := sumDesc (π ≫ sumInl _ _) (π ≫ sumInr _ _)
  let γ : sumSet Q₀ Q₀ ⟶ cellSet.{u} (part (j + 1) h K) :=
    sumDesc (unitEnd h 0 K) (unitEnd h 1 K)
  have w : α ≫ glueMap h K = π₂ ≫ γ := by
    ext X (p | p)
    · exact congrArg (fun t => t.app X p) (cellMap_endHom_glueMap.{u} h 0 K)
    · exact congrArg (fun t => t.app X p) (cellMap_endHom_glueMap.{u} h 1 K)
  classical
  have hβ : ∀ X, Function.Surjective ((glueMap.{u} h K).app X) := fun X q => by
    obtain ⟨⟨⟨φ, i⟩, hi⟩⟩ := q
    refine ⟨ULift.up ⟨(φ, i), fun hb => hi ((mem_part_succ_iff h K φ).2 (Or.inl hb))⟩, ?_⟩
    exact congrArg ULift.up (Subtype.ext (Prod.ext rfl (ite_eq_right_iff.2 fun hb => (hi hb).symm)))
  have hπ : ∀ X, Function.Surjective (π₂.app X) := by
    have h₀ : ∀ X (q : Q₀.obj X), ∃ p, π.app X p = q := fun X q =>
      ⟨ULift.up ⟨(q.down.2.unop, 0), fun _ => rfl⟩,
        ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) rfl)⟩
    rintro X (q | q)
    · obtain ⟨p, hp⟩ := h₀ X q
      exact ⟨Sum.inl p, congrArg Sum.inl hp⟩
    · obtain ⟨p, hp⟩ := h₀ X q
      exact ⟨Sum.inr p, congrArg Sum.inr hp⟩
  have hfib : ∀ X (x y : (cellSet.{u} (part j (stepEq h) (headIndex ⦋1⦌ K))).obj X),
      (glueMap.{u} h K).app X x = (glueMap.{u} h K).app X y →
        x = y ∨ ∃ s t, α.app X s = x ∧ α.app X t = y ∧ π₂.app X s = π₂.app X t := by
    rintro X ⟨⟨⟨φ, i⟩, hi⟩⟩ ⟨⟨⟨φ', i'⟩, hi'⟩⟩ e
    have eφ : φ = φ' := congrArg (fun t => t.down.1.1) e
    subst eφ
    have ei : (if (part (j + 1) h K).Mem φ then 0 else i) =
        if (part (j + 1) h K).Mem φ then 0 else i' := congrArg (fun t => t.down.1.2) e
    by_cases hB : (part (j + 1) h K).Mem φ
    · rcases (mem_part_succ_iff h K φ).1 hB with hb | ⟨a, ha⟩
      · exact Or.inl (congrArg ULift.up (Subtype.ext (Prod.ext rfl ((hi hb).trans (hi' hb).symm))))
      · obtain ⟨v, ψ, rfl⟩ := exists_eq_comp_endHom h K φ ha
        let p : ∀ k : Fin (Nat.succ X.1), ((part j (stepEq h) _).Mem
            (ψ ≫ (slot j (stepEq h)).map (endHom v K)) → k = 0) → P₀.obj X := fun k hk =>
          ULift.up ⟨(ψ, k), fun hb => hk ((mem_looped_slot_iff (stepEq h) (endHom v K) ψ).2 hb)⟩
        fin_cases v
        · exact Or.inr ⟨Sum.inl (p i hi), Sum.inl (p i' hi'), rfl, rfl,
            congrArg Sum.inl (ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) rfl))⟩
        · exact Or.inr ⟨Sum.inr (p i hi), Sum.inr (p i' hi'), rfl, rfl,
            congrArg Sum.inr (ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) rfl))⟩
    · rw [if_neg hB, if_neg hB] at ei
      exact Or.inl (congrArg ULift.up (Subtype.ext (Prod.ext rfl ei)))
  have sq := coherentNat.isPullback_precomp_of_glued (G := diagram C) α π₂ (glueMap h K) γ w
    hβ hπ hfib
  have := isIso_lift_res_sum P₀ P₀ (diagram C)
  have := isIso_lift_res_sum Q₀ Q₀ (diagram C)
  refine sq.of_iso (Iso.refl _) (Iso.refl _)
    (asIso (lift (coherentNat.res (sumInl Q₀ Q₀) (diagram C))
      (coherentNat.res (sumInr Q₀ Q₀) (diagram C))))
    (asIso (lift (coherentNat.res (sumInl P₀ P₀) (diagram C))
      (coherentNat.res (sumInr P₀ P₀) (diagram C)))) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [asIso_hom, Iso.refl_hom, Category.id_comp, comp_lift, res_comp (sumInl_desc _ _),
      res_comp (sumInr_desc _ _)]
  · rw [asIso_hom, Iso.refl_hom, Category.id_comp, comp_lift, res_comp (sumInl_desc _ _),
      res_comp (sumInr_desc _ _)]
  · rw [asIso_hom, asIso_hom, comp_lift, res_comp (sumInl_desc _ _),
      res_comp (sumInr_desc _ _), lift_map,
      res_comp (a := π) (b := sumInl _ _) rfl, res_comp (a := π) (b := sumInr _ _) rfl]

/-- The ends of the maps out of the cells form a Kan fibration. -/
theorem fibration_cellEnds (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (K : Fin M → SimplexCategory) : Fibration (cellEnds C h K) := by
  let P₀ := cellSet.{u} (part j (stepEq h) (headIndex ⦋0⦌ K))
  let α : sumSet P₀ P₀ ⟶ cellSet.{u} (part j (stepEq h) (headIndex ⦋1⦌ K)) :=
    sumDesc (cellMap j (stepEq h) (endHom 0 K)) (cellMap j (stepEq h) (endHom 1 K))
  have hα : ∀ X, Function.Injective (α.app X) := by
    rintro X x y e
    have key : ∀ (p q : P₀.obj X) (v w : Fin 2),
        (cellMap.{u} j (stepEq h) (endHom v K)).app X p =
          (cellMap.{u} j (stepEq h) (endHom w K)).app X q → v = w ∧ p = q := fun p q v w e => by
      obtain ⟨h₁, h₂⟩ := endHom_cancel h
        (show p.down.1.1 ≫ _ = q.down.1.1 ≫ _ from congrArg (fun t => t.down.1.1) e)
      exact ⟨h₁, ULift.ext _ _ (Subtype.ext (Prod.ext h₂ (congrArg (fun t => t.down.1.2) e)))⟩
    rcases x with p | p <;> rcases y with q | q
    · exact congrArg Sum.inl (key p q 0 0 e).2
    · exact absurd (key p q 0 1 e).1 (by decide)
    · exact absurd (key p q 1 0 e).1 (by decide)
    · exact congrArg Sum.inr (key p q 1 1 e).2
  have := coherentNat.mono_whiskerRight_discrete α hα
  have := isIso_lift_res_sum P₀ P₀ (diagram C)
  have hf : Fibration (coherentNat.res α (diagram C)) :=
    coherentNat.fibration_precomp_of_mono _ fun d => kC d.1 d.2
  have e : cellEnds C h K = coherentNat.res α (diagram C) ≫
      lift (coherentNat.res (sumInl P₀ P₀) (diagram C))
        (coherentNat.res (sumInr P₀ P₀) (diagram C)) := by
    rw [comp_lift, res_comp (sumInl_desc _ _), res_comp (sumInr_desc _ _)]
  rw [e]
  infer_instance

/-- The gluing, natural in the index. -/
def glueNat : cellMaps C (j + 1) h ⟶ (cellMaps C j (stepEq h)).curry _⦋1⦌ where
  app K := coherentNat.res (glueMap h K.unop) (diagram C)
  naturality K K' f := by
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
    refine congrArg (fun t => coherentNat.precomp t (diagram C)) ?_
    ext X Δ p
    obtain ⟨⟨⟨φ, i⟩, hi⟩⟩ := p
    refine congrArg ULift.up (Subtype.ext (Prod.ext rfl ?_))
    classical
    exact if_congr (mem_looped_slot_iff h f.unop φ).symm rfl rfl

/-- An end at `⟨0⟩`, natural in the index. -/
def unitEndNat (v : Fin 2) : cellMaps C (j + 1) h ⟶ (zeroMaps C j (stepEq h)).curry _⦋0⦌ where
  app K := coherentNat.res (unitEnd h v K.unop) (diagram C)
  naturality K K' f := by
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
    refine congrArg (fun t => coherentNat.precomp t (diagram C)) ?_
    ext X Δ p
    refine congrArg ULift.up (Subtype.ext (Prod.ext ?_ rfl))
    have e : (consFunctor M).map (Prod.mkHom (𝟙 ⦋0⦌) f.unop) ≫ endHom v K.unop =
        endHom v K'.unop ≫ (consOne M).map f.unop := by
      refine ((consFunctor M).map_comp _ _).symm.trans (Eq.trans ?_ ((consFunctor M).map_comp _ _))
      exact congrArg (consFunctor M).map (Prod.ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    show (p.down.2.unop ≫ (slot j (stepEq h)).map (endHom v K'.unop)) ≫
        (slot j (stepEq h)).map ((consOne M).map f.unop) =
      (p.down.2.unop ≫ (slot j (stepEq h)).map ((consFunctor M).map (Prod.mkHom (𝟙 ⦋0⦌) f.unop))) ≫
        (slot j (stepEq h)).map (endHom v K.unop)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    refine ((slot j (stepEq h)).map_comp _ _).symm.trans
      (Eq.trans ?_ ((slot j (stepEq h)).map_comp _ _))
    exact congrArg (slot j (stepEq h)).map e.symm

/-- The source and target of the glued arrows are the ends at `⟨0⟩`. -/
theorem glueNat_ends :
    glueNat C h ≫ (cellMaps C j (stepEq h)).ends =
      lift (unitEndNat C h 0) (unitEndNat C h 1) ≫
        ((NUpleSimplicialSpace.curryMap (unitMaps C j (stepEq h))).app (op ⦋0⦌) ⊗ₘ
          (NUpleSimplicialSpace.curryMap (unitMaps C j (stepEq h))).app (op ⦋0⦌)) := by
  refine NatTrans.ext (funext fun K => ?_)
  exact (isPullback_step C h K.unop).w

/-- The maps out of the bigger cell, as arrows of maps out of the cells with ends at `⟨0⟩`. -/
def stepMap : cellMaps C (j + 1) h ⟶ NUpleSimplicialSpace.relHom (unitMaps C j (stepEq h)) :=
  hoPullbackFunctor.lift (glueNat_ends C h)

/-- One more looped direction is one step of closed cells. -/
theorem isWeakEquivalence_stepMap_app (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (K : (Fin M → SimplexCategory)ᵒᵖ) : HigherCat.IsWeakEquivalence ((stepMap C h).app K) := by
  have := fibration_cellEnds C h kC K.unop
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_step C h K.unop)

/-- The maps at `⟨0⟩` of the bigger cell have the ends of those of the cell. -/
theorem unitMaps_unitEnds :
    unitMaps C (j + 1) h ≫ lift (unitEndNat C h 0) (unitEndNat C h 1) =
      (zeroMaps C j (stepEq h)).ends := by
  have e : ∀ v : Fin 2, unitMaps C (j + 1) h ≫ unitEndNat C h v =
      (zeroMaps C j (stepEq h)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op := fun v => by
    refine NatTrans.ext (funext fun K => ?_)
    refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
    refine congrArg (fun t => coherentNat.precomp t (diagram C)) ?_
    ext X Δ p
    exact ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) rfl)
  rw [comp_lift, e, e]
  rfl

/-- The step is compatible with the maps at `⟨0⟩`. -/
theorem unitMaps_stepMap :
    unitMaps C (j + 1) h ≫ stepMap C h =
      NUpleSimplicialSpace.relUnit (unitMaps C j (stepEq h)) := by
  refine NatTrans.ext (funext fun K => ?_)
  refine (hoPullback.comp_lift (NatTrans.congr_app (glueNat_ends C h) K) _).trans
    (hoPullback.lift_congr _ ?_ ?_)
  · refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
    refine congrArg (fun t => coherentNat.precomp t (diagram C)) ?_
    ext X Δ p
    exact ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) rfl)
  · exact NatTrans.congr_app (unitMaps_unitEnds C h) K

/-- The arrow of the cell is the identity of the cell of arrows. -/
theorem glueNat_evalAt (K : Fin M → SimplexCategory) :
    (glueNat C h).app (op K) ≫ coherentNat.evalAt (G := diagram C)
        (((1 : ℕ), op ((slot j (stepEq h)).obj (headIndex ⦋1⦌ K))) : Ix N)
        (LoopFibres.generator _ (fun ⟨d, hd, hc⟩ => LoopFibres.not_const_id
          (slot_low j (stepEq h) d hd (𝟙 _)).1 hc)) =
      coherentNat.evalAt (G := diagram C) (((1 : ℕ), op ((slot (j + 1) h).obj K)) : Ix N)
        (LoopFibres.generator (part (j + 1) h K) (fun ⟨d, hd, hc⟩ => LoopFibres.not_const_id
          (slot_low (j + 1) h d hd (𝟙 _)).1 hc)) := by
  refine (coherentNat.precomp_evalAt _ _ _).trans ?_
  refine congrArg _ (congrArg ULift.up (Subtype.ext (Prod.ext rfl ?_)))
  classical
  exact if_neg fun ⟨d, hd, hc⟩ =>
    LoopFibres.not_const_id (slot_low (j + 1) h d hd (𝟙 _)).1 hc

end Step

/-! ### The cell and the iteration -/

/-- The identity of a looped cell is not in the boundary. -/
theorem not_part_id (j : ℕ) {M : ℕ} (h : M + j = N) (K : Fin M → SimplexCategory) :
    ¬ (part j h K).Mem (𝟙 _) :=
  fun ⟨d, hd, hc⟩ => LoopFibres.not_const_id (slot_low j h d hd (𝟙 _)).1 hc

/-- The cell under a map out of a looped cell. -/
abbrev cellValue (j : ℕ) {M : ℕ} (h : M + j = N) (K : Fin M → SimplexCategory) :
    (cellMaps C j h).obj (op K) ⟶ (C.obj (1 : ℕ)).obj (op ((slot j h).obj K)) :=
  coherentNat.evalAt (G := diagram C) (((1 : ℕ), op ((slot j h).obj K)) : Ix N)
    (LoopFibres.generator _ (not_part_id j h K))

open NUpleSimplicialSpace in
/-- The maps out of cells with `j + k` looped directions, as closed `k`-cells of the maps out of
those with `j`. -/
def toRel : ∀ (k j : ℕ) {n : ℕ} (h : n + k + j = N) (j' : ℕ) (h' : n + j' = N) (_ : j + k = j'),
    cellMaps C j' h' ⟶ relLooping k (unitMaps C j h)
  | 0, j, n, h, j', h', hj => eqToHom (by subst hj; rfl)
  | k + 1, j, n, h, j', h', hj =>
    toRel k (j + 1) (by omega) j' h' (by omega) ≫
      relLoopingMap k (𝟙 _) (stepMap C (j := j) (M := n + k) (by omega))
        ((unitMaps_stepMap C _).trans (Category.id_comp _).symm)

open NUpleSimplicialSpace in
/-- The comparison is a weak equivalence. -/
theorem isWeakEquivalence_toRel_app (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K)) :
    ∀ (k j : ℕ) {n : ℕ} (h : n + k + j = N) (j' : ℕ) (h' : n + j' = N) (hj : j + k = j')
      (K : (Fin n → SimplexCategory)ᵒᵖ),
      HigherCat.IsWeakEquivalence ((toRel C k j h j' h' hj).app K)
  | 0, j, n, h, j', h', hj, K => by
    subst hj
    exact isWeakEquivalence_id _
  | k + 1, j, n, h, j', h', hj, K => by
    have h₁ : n + k + (j + 1) = N := by omega
    refine (isWeakEquivalence_toRel_app kC k (j + 1) h₁ j' h' (by omega) K).comp ?_
    exact isWeakEquivalence_relLoopingMap_app k (𝟙 _) (stepMap C h₁) _
        (fun M => kanComplex_zeroMaps C kC (j + 1) h₁ M)
        (fun M => kanComplex_cellMaps C kC (j + 1) h₁ M)
        (fun M => kanComplex_zeroMaps C kC j (stepEq h₁) _)
        (fun M => kanComplex_relHom_obj _ (kanComplex_zeroMaps C kC j (stepEq h₁))
          (kanComplex_cellMaps C kC j (stepEq h₁)) M)
        (fun _ => isWeakEquivalence_id _)
        (fun M => isWeakEquivalence_stepMap_app C h₁ kC M) K

open NUpleSimplicialSpace in
/-- The comparison lies over the cell. -/
theorem toRel_app_toCell :
    ∀ (k j : ℕ) {n : ℕ} (h : n + k + j = N) (j' : ℕ) (h' : n + j' = N) (hj : j + k = j')
      (K : Fin n → SimplexCategory),
      ∃ e : (slot j h).obj (loopIndex k K) = (slot j' h').obj K,
        (toRel C k j h j' h' hj).app (op K) ≫ relLooping.toCell k (unitMaps C j h) K ≫
            cellValue C j h (loopIndex k K) =
          cellValue C j' h' K ≫
            eqToHom (congrArg (fun t => (C.obj (1 : ℕ)).obj (op t)) e.symm)
  | 0, j, _, h, j', h', hj, K => by
    obtain rfl : j = j' := hj
    exact ⟨rfl, ((Category.id_comp _).trans (Category.id_comp _)).trans (Category.comp_id _).symm⟩
  | k + 1, j, n, h, j', h', hj, K => by
    have h₁ : n + k + (j + 1) = N := by omega
    obtain ⟨e, hc⟩ := toRel_app_toCell k (j + 1) h₁ j' h' (by omega) K
    have hs : unitMaps C (j + 1) h₁ ≫ stepMap C h₁ =
        𝟙 _ ≫ relUnit (unitMaps C j (stepEq h₁)) :=
      (unitMaps_stepMap C h₁).trans (Category.id_comp _).symm
    refine ⟨e, ?_⟩
    refine Eq.trans ?_ hc
    have hfst : (stepMap C h₁).app (op (loopIndex k K)) ≫ hoPullback.fst _ _ =
        (glueNat C h₁).app (op (loopIndex k K)) :=
      hoPullback.lift_fst (NatTrans.congr_app (glueNat_ends C h₁) (op (loopIndex k K)))
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    show _ ≫ (relLooping.toCell k (relUnit (unitMaps C j (stepEq h₁))) K ≫
      hoPullback.fst _ _) ≫ _ = _
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (relLoopingMap_app_toCell k (𝟙 _) (stepMap C h₁) hs K)).trans ?_
    refine (Category.assoc _ _ _).trans
      (congrArg (relLooping.toCell k (unitMaps C (j + 1) h₁) K ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hfst).trans ?_)
    exact glueNat_evalAt C h₁ (loopIndex k K)

/-! ### No looped direction -/

section Base

/-- With no looped direction the pointed cell is the corepresented cell. -/
def toArrowCell {M : ℕ} (h : M + 0 = N) (K : Fin M → SimplexCategory) :
    cellSet.{u} (part 0 h K) ⟶
      corepresented.{u} (((1 : ℕ), op ((slot 0 h).obj K)) : Ix N) where
  app X := ↾fun p => ULift.up
    (Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => p.down.1.2) p.down.1.1.op)
  naturality X Y f := by
    ext p
    refine congrArg ULift.up (Prod.ext ?_ rfl)
    refine SegalGamma.hom_ext fun t => ?_
    induction t using Fin.cases with
    | zero => exact f.1.hom.map_point.symm
    | succ t =>
      classical
      exact if_neg fun ⟨_, hd, _⟩ => absurd hd (Nat.not_lt_zero _)

/-- The cell with no looped direction is corepresented. -/
theorem isIso_toArrowCell {M : ℕ} (h : M + 0 = N) (K : Fin M → SimplexCategory) :
    IsIso (toArrowCell.{u} h K) := by
  have : ∀ X, IsIso ((toArrowCell.{u} h K).app X) := fun X => by
    rw [isIso_iff_bijective]
    refine ⟨fun p q e => ?_, fun a => ⟨ULift.up ⟨(a.down.2.unop, a.down.1.hom.toFun (1 : Fin 2)),
      fun ⟨_, hd, _⟩ => absurd hd (Nat.not_lt_zero _)⟩, ?_⟩⟩
    · refine ULift.ext _ _ (Subtype.ext (Prod.ext (congrArg (fun t => t.down.2.unop) e) ?_))
      exact congrArg (fun t => t.down.1.hom.toFun (1 : Fin 2)) e
    · refine ULift.ext _ _ (Prod.ext (SegalGamma.hom_ext fun t => ?_) rfl)
      induction t using Fin.cases with
      | zero => exact a.down.1.hom.map_point.symm
      | succ t =>
        obtain rfl : t = 0 := Subsingleton.elim _ _
        rfl
  exact NatIso.isIso_of_isIso_app _

variable {n k : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))

/-- The levels at `⟨0⟩` as maps out of their cells. -/
def zeroSection : A.obj (0 : ℕ) ⟶ zeroMaps A 0 (rfl : n + k + 0 = n + k) where
  app K := (cobar.unit (diagram A)).app (((0 : ℕ), K) : Ix (n + k))
  naturality K K' f := by
    have e : (diagram A).map (Prod.mkHom (@CategoryStruct.id SegalGamma _ (0 : ℕ)) f) =
        (A.obj (0 : ℕ)).map f := by
      show (A.map (𝟙 _)).app _ ≫ _ = _
      rw [A.map_id]
      exact Category.id_comp _
    refine Eq.trans ?_ ((cobar.unit (diagram A)).naturality
      (Prod.mkHom (@CategoryStruct.id SegalGamma _ (0 : ℕ)) f))
    exact congrArg (· ≫ _) e.symm

/-- The levels at `⟨1⟩` as maps out of their cells. -/
def cellSection : A.obj (1 : ℕ) ⟶ cellMaps A 0 (rfl : n + k + 0 = n + k) where
  app K := (cobar.unit (diagram A)).app (((1 : ℕ), K) : Ix (n + k)) ≫
    coherentNat.res (toArrowCell rfl K.unop) (diagram A)
  naturality K K' f := by
    have e : (diagram A).map (Prod.mkHom (@CategoryStruct.id SegalGamma _ (1 : ℕ)) f) =
        (A.obj (1 : ℕ)).map f := by
      show (A.map (𝟙 _)).app _ ≫ _ = _
      rw [A.map_id]
      exact Category.id_comp _
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((congrArg (· ≫ _) e.symm).trans ((cobar.unit (diagram A)).naturality
      (Prod.mkHom (@CategoryStruct.id SegalGamma _ (1 : ℕ)) f)))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
    refine congrArg (fun t => coherentNat.precomp t (diagram A)) ?_
    ext X Δ p
    refine ULift.ext _ _ (Prod.ext ?_ rfl)
    exact Category.id_comp _

/-- The sections commute with the maps from `⟨0⟩`. -/
theorem unitHom_cellSection :
    A.map (SegalGamma.unitHom (1 : ℕ)) ≫ cellSection A = zeroSection A ≫ unitMaps A 0 rfl := by
  ext K : 2
  show (A.map _).app K ≫ _ ≫ _ = _ ≫ _
  have e : (diagram A).map (Prod.mkHom (SegalGamma.unitHom (1 : ℕ)) (𝟙 K)) =
      (A.map (SegalGamma.unitHom (1 : ℕ))).app K := by
    show _ ≫ (A.obj _).map (𝟙 K) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((congrArg (· ≫ _) e.symm).trans ((cobar.unit (diagram A)).naturality
    (Prod.mkHom (SegalGamma.unitHom (1 : ℕ)) (𝟙 K))))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
  refine congrArg (fun t => coherentNat.precomp t (diagram A)) ?_
  ext X Δ p
  exact ULift.ext _ _ (Prod.ext (hom_zero_ext _ _) (Category.id_comp _))

/-- The section at `⟨1⟩` is a weak equivalence. -/
theorem isWeakEquivalence_cellSection_app (K : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((cellSection A).app K) := by
  have := isIso_toArrowCell.{u} (N := n + k) rfl K.unop
  have : IsIso (coherentNat.res (toArrowCell.{u} (N := n + k) rfl K.unop) (diagram A)) :=
    ⟨coherentNat.res (inv (toArrowCell.{u} rfl K.unop)) (diagram A),
      (coherentNat.precomp_comp _ _ _).symm.trans (by
        rw [← Functor.whiskerRight_comp, IsIso.inv_hom_id, Functor.whiskerRight_id']
        exact coherentNat.precomp_id _ _),
      (coherentNat.precomp_comp _ _ _).symm.trans (by
        rw [← Functor.whiskerRight_comp, IsIso.hom_inv_id, Functor.whiskerRight_id']
        exact coherentNat.precomp_id _ _)⟩
  exact (cobar.isWeakEquivalence_unit_app (diagram A) _).comp
    (@isWeakEquivalence_of_isIso _ _ _ this)

/-- The section at `⟨1⟩` has the cell as value. -/
theorem cellSection_cellValue (K : Fin (n + k) → SimplexCategory) :
    (cellSection A).app (op K) ≫ cellValue A 0 rfl K = 𝟙 _ := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (coherentNat.precomp_evalAt _ _ _)).trans ?_
  refine Eq.trans ?_ (cobar.unit_eval (diagram A) (((1 : ℕ), op K) : Ix (n + k)))
  refine congrArg (_ ≫ ·) ?_
  refine congrArg (coherentNat.evalAt _) (ULift.ext _ _ (Prod.ext (SegalGamma.hom_ext fun t => ?_)
    rfl))
  induction t using Fin.cases with
  | zero => rfl
  | succ t =>
    obtain rfl : t = 0 := Subsingleton.elim _ _
    rfl

open NUpleSimplicialSpace in
/-- **Maps out of looped cells are the iterated looping.**  For levels that are Kan, those at
`⟨0⟩` contractible, the coherent maps out of the looped cell over `(1, …, 1, K)` and the level
`K` of the `k`-fold looping of `A⟨1⟩` at the unit map to one space by weak equivalences, and the
cells under corresponding points agree. -/
theorem exists_looping_cospan (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (cA : ∀ K, HigherCat.IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj K)))
    (e : (A.obj (0 : ℕ)).Obj) (K : Fin n → SimplexCategory) :
    ∃ (L : SSet.{u}) (p : L ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K)))
      (he : loopIndex k K = (slot k (rfl : n + k = n + k)).obj K)
      (a : (cellMaps A k rfl).obj (op K) ⟶ L)
      (b : ((loopGamma k A e).obj (1 : ℕ)).obj (op K) ⟶ L),
      HigherCat.IsWeakEquivalence a ∧ HigherCat.IsWeakEquivalence b ∧
        a ≫ p = cellValue A k rfl K ≫
          eqToHom (congrArg (fun t => (A.obj (1 : ℕ)).obj (op t)) he.symm) ∧
        b ≫ p = iteratedLooping.toCell k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) K := by
  obtain ⟨he, hca⟩ :=
    toRel_app_toCell A k 0 (rfl : n + k + 0 = n + k) k rfl (Nat.zero_add k) K
  let a := (toRel A k 0 (rfl : n + k + 0 = n + k) k rfl (Nat.zero_add k)).app (op K)
  have ha := isWeakEquivalence_toRel_app A kA k 0 (rfl : n + k + 0 = n + k) k rfl
    (Nat.zero_add k) (op K)
  let u₀ := unitMaps A 0 (rfl : n + k + 0 = n + k)
  refine ⟨(relLooping k u₀).obj (op K),
    relLooping.toCell k u₀ K ≫ cellValue A 0 rfl (loopIndex k K), he, a,
    (loopToRel k (A.map (SegalGamma.unitHom (1 : ℕ))) e).app (op K) ≫
      (relLoopingMap k (zeroSection A) (cellSection A) (unitHom_cellSection A)).app (op K),
    ha, ?_, hca, ?_⟩
  · exact (isWeakEquivalence_loopToRel_app k _ e (kA _) (kA _) cA (op K)).comp
      (isWeakEquivalence_relLoopingMap_app k (zeroSection A) (cellSection A)
        (unitHom_cellSection A) (kA _) (kA _) (kanComplex_zeroMaps A kA 0 rfl)
        (kanComplex_cellMaps A kA 0 rfl)
        (fun M => cobar.isWeakEquivalence_unit_app (diagram A) _)
        (isWeakEquivalence_cellSection_app A) (op K))
  · refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (loopToRel_app_toCell k (A.map (SegalGamma.unitHom (1 : ℕ))) e K)
    refine congrArg ((loopToRel k _ e).app (op K) ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (relLoopingMap_app_toCell k (zeroSection A) (cellSection A)
      (unitHom_cellSection A) K)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (relLooping.toCell k _ K ≫ ·) (cellSection_cellValue A _)).trans
      (Category.comp_id _)

/-- The multi-index of the closed `k`-morphisms is the looped one at `(0, …, 0)`. -/
theorem slot_zeroIndex :
    (slot k (rfl : n + k = n + k)).obj (zeroIndex n) = morphismIndex (n + k) k := by
  funext d
  rcases Nat.lt_or_ge d.val k with hd | hd
  · exact (slot_low k rfl d hd (𝟙 _)).1.trans (morphismIndex_of_lt hd).symm
  · have : d.val - k < n := by omega
    obtain ⟨e, -, -⟩ := slot_high k rfl d (⟨d.val - k, this⟩ : Fin n) (by simp; omega)
      (𝟙 (zeroIndex n))
    exact e.trans (morphismIndex_of_le hd).symm

/-- **Maps out of a looped cell of any index `(1, …, 1, K)`.**  The coherent maps out of the
pointed cell of the index `c` with the first `k` directions looped, and the level `K` of the
`k`-fold looping of `A⟨1⟩` at the unit, map to one space by weak equivalences, over the cell. -/
theorem exists_pointedCell_cospan {k : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (cA : ∀ K, HigherCat.IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj K)))
    (e : (A.obj (0 : ℕ)).Obj) (K : Fin n → SimplexCategory) {c : Fin (n + k) → SimplexCategory}
    (ec : c = NUpleSimplicialSpace.loopIndex k K) (hc : ¬ (UnitPart.looped k c).Mem (𝟙 c)) :
    ∃ (L : SSet.{u}) (p : L ⟶ (A.obj (1 : ℕ)).obj (op (NUpleSimplicialSpace.loopIndex k K)))
      (a : coherentNat (pointedCellDiagram.{u} (UnitPart.looped k c)) (diagram A) ⟶ L)
      (b : ((loopGamma k A e).obj (1 : ℕ)).obj (op K) ⟶ L),
      HigherCat.IsWeakEquivalence a ∧ HigherCat.IsWeakEquivalence b ∧
        a ≫ p = coherentNat.evalAt (G := diagram A) (((1 : ℕ), op c) : Ix (n + k))
            (LoopFibres.generator _ hc) ≫
          eqToHom (congrArg (fun t => (A.obj (1 : ℕ)).obj (op t)) ec) ∧
        b ≫ p = NUpleSimplicialSpace.iteratedLooping.toCell k (A.obj (1 : ℕ))
          (gammaBase A e (1 : ℕ)) K := by
  obtain ⟨L, p, he, a, b, ha, hb, hpa, hpb⟩ := exists_looping_cospan A kA cA e K
  obtain rfl : c = (slot k (rfl : n + k = n + k)).obj K := ec.trans he
  exact ⟨L, p, a, b, ha, hb, hpa, hpb⟩

/-- **The space of objects of the looping.**  For a `Γ`-object with Kan levels, those at `⟨0⟩`
contractible, `loopObjects` and the objects of the `k`-fold looping of the whole object at the
unit, at `⟨1⟩`, map to one space by weak equivalences, and the cells under corresponding points
agree. -/
theorem exists_loopObjects_cospan {k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + k))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (cA : ∀ K, HigherCat.IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj K)))
    (e : (A.obj (0 : ℕ)).Obj) :
    ∃ (L : SSet.{u})
      (p : L ⟶ (A.obj (1 : ℕ)).obj (op (NUpleSimplicialSpace.loopIndex k (zeroIndex (n + 1)))))
      (he : NUpleSimplicialSpace.loopIndex k (zeroIndex (n + 1)) =
        morphismIndex (n + 1 + k) k)
      (a : loopObjects ⟨k, by omega⟩ A ⟶ L)
      (b : ((loopGamma k A e).obj (1 : ℕ)).obj (op (zeroIndex (n + 1))) ⟶ L),
      HigherCat.IsWeakEquivalence a ∧ HigherCat.IsWeakEquivalence b ∧
        a ≫ p = coherentNat.evalAt (G := diagram A)
            (((1 : ℕ), op (morphismIndex (n + 1 + k) k)) : Ix (n + 1 + k))
            (LoopFibres.generator _ (not_looped_id ⟨k, by omega⟩)) ≫
          eqToHom (congrArg (fun t => (A.obj (1 : ℕ)).obj (op t)) he.symm) ∧
        b ≫ p = NUpleSimplicialSpace.iteratedLooping.toCell k (A.obj (1 : ℕ))
          (gammaBase A e (1 : ℕ)) (zeroIndex (n + 1)) := by
  have he : NUpleSimplicialSpace.loopIndex k (zeroIndex (n + 1)) =
      morphismIndex (n + 1 + k) k := by
    obtain ⟨-, -, he, -⟩ := exists_looping_cospan A kA cA e (zeroIndex (n + 1))
    exact he.trans slot_zeroIndex
  obtain ⟨L, p, a, b, ha, hb, hpa, hpb⟩ := exists_pointedCell_cospan A kA cA e
    (zeroIndex (n + 1)) he.symm (not_looped_id ⟨k, by omega⟩)
  exact ⟨L, p, he, a, b, ha, hb, hpa, hpb⟩

end Base

end CobordismSingularities.LoopingLink

end
