import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.Contraction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.Step
import Canon.Lemmas.DerivedGeometry.AnimatedDG.RelativeForms
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms

/-!
# Suspensions by the relative classes of simplices

For a dg algebra `S` over a `ℚ`-algebra the forms with coefficients in `S` make a fillable complex
of simplicial abelian groups. A map `g : N → Z_e` to the cycles of degree `e` gives maps from the
combinations of the cells of `Δⁿ` with coefficients in `N` to the cycles of degree `e - n`:
a cell `θ` goes to the pullback of the class of `Δⁿ` along `θ`, times the image of the
coefficient. When `g` is a Moore equivalence, `S` has no homology in negative degrees and `e ≤ 0`,
so are all these maps.

* `DerivedGeometry.formsComplex S`, `DerivedGeometry.isFillable_formsComplex`.
* `DerivedGeometry.classPairing`, `DerivedGeometry.isMooreEquivalence_classPairing`.
-/

universe u

open CategoryTheory Simplicial Opposite DirectSum
open DerivedGeometry.simplexCells

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k)

/-- The differential on the elements of one degree of `S ⊗ Ω(Δ^•)`. -/
def formsPartD (e : ℤ) : formsPart S (e + 1) ⟶ formsPart S e where
  app d := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun x => ⟨((tensorForms S).obj d).obj.d x.1, by
        simpa using ((tensorForms S).obj d).obj.d_mem x.2⟩)
      fun x y => Subtype.ext (map_add ((tensorForms S).obj d).obj.d x.1 y.1))
  naturality d d' g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact (((tensorForms S).map g).hom.map_d x.1).symm

/-- The complex of forms with coefficients in `S`, a simplicial abelian group in each degree. -/
def formsComplex : SimplicialComplexes.{u} :=
  ChainComplex.of (formsPart S) (formsPartD S) fun _ =>
    NatTrans.ext (funext fun d => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      Subtype.ext (((tensorForms S).obj d).obj.d_d x.1)))

variable {S}

theorem formsComplex_d_val {e e' : ℤ} (h : e' + 1 = e) {d : SimplexCategoryᵒᵖ}
    (x : (formsPart S e).obj d) :
    (((formsComplex S).d e e').app d x).1 = ((tensorForms S).obj d).obj.d x.1 := by
  subst h
  rw [show (formsComplex S).d (e' + 1) e' = formsPartD S e' from ChainComplex.of_d _ _ _]
  rfl

theorem mem_cycles_formsComplex {e : ℤ} {d : SimplexCategoryᵒᵖ} {x : (formsPart S e).obj d}
    (hx : ((tensorForms S).obj d).obj.d x.1 = 0) (e'' : ℤ) :
    ((formsComplex S).d e e'').app d x = 0 := by
  by_cases h : e'' + 1 = e
  · exact Subtype.ext ((formsComplex_d_val h x).trans hx)
  · rw [(formsComplex S).shape e e'' (fun hh => h (by simpa [ComplexShape.down] using hh))]
    rfl

theorem d_val_cycle {e : ℤ} {d : SimplexCategoryᵒᵖ}
    (z : (cyclesObj (formsComplex S) e).obj d) : ((tensorForms S).obj d).obj.d z.1.1 = 0 :=
  (formsComplex_d_val (sub_add_cancel e 1) z.1).symm.trans
    (congrArg Subtype.val (AddSubgroup.mem_iInf.1 z.2 (e - 1)))

variable (S) in
/-- The forms with coefficients in a dg algebra over a `ℚ`-algebra make a fillable complex. -/
theorem isFillable_formsComplex [Algebra ℚ k] : IsFillable (formsComplex S) where
  sphere _ _ _ hx := DGModule.exists_formsPart_faces_eq hx
  horn e e' h n v z hz hvz := by
    obtain rfl : e' = e - 1 := by omega
    obtain ⟨c, hc, hvc, hdc⟩ := exists_horn_primitive S v (m := e) z.2
      (fun j hj => congrArg Subtype.val (hvz j hj))
      ((formsComplex_d_val (sub_add_cancel (e - 1) 1) z).symm.trans
        (congrArg Subtype.val (hz _)))
    exact ⟨⟨c, hc⟩, fun j hj => Subtype.ext (hvc j hj),
      Subtype.ext ((formsComplex_d_val h _).trans hdc)⟩

variable (S) in
/-- The class of `Δⁿ` in `S ⊗ Ω(Δⁿ)`. -/
def simplexClass (n : ℕ) : ((tensorForms S).obj (op ⦋n⦌)).obj.carrier :=
  ((formsIncl S).app (op ⦋n⦌)).hom.toAlgHom (PolynomialForm.relativeClass k n)

variable (S) in
/-- The element of `S ⊗ Ω(Δⁿ⁺¹)` whose differential is the class. -/
def simplexClassLift (n : ℕ) : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.carrier :=
  ((formsIncl S).app (op ⦋n + 1⦌)).hom.toAlgHom (PolynomialForm.relativeLift k n)

theorem simplexClass_mem (n : ℕ) :
    simplexClass S n ∈ ((tensorForms S).obj (op ⦋n⦌)).obj.deg (-(n : ℤ)) :=
  ((formsIncl S).app (op ⦋n⦌)).hom.map_mem (PolynomialForm.relativeClass_mem k n)

theorem simplexClassLift_mem (n : ℕ) :
    simplexClassLift S n ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg (-(n : ℤ)) :=
  ((formsIncl S).app (op ⦋n + 1⦌)).hom.map_mem (PolynomialForm.relativeLift_mem k n)

theorem d_simplexClass (n : ℕ) :
    ((tensorForms S).obj (op ⦋n⦌)).obj.d (simplexClass S n) = 0 :=
  (((formsIncl S).app (op ⦋n⦌)).hom.map_d _).symm.trans
    ((congrArg _ (PolynomialForm.d_relativeClass k n)).trans (map_zero _))

theorem d_simplexClassLift (n : ℕ) :
    ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d (simplexClassLift S n) = simplexClass S (n + 1) :=
  (((formsIncl S).app (op ⦋n + 1⦌)).hom.map_d _).symm.trans
    (congrArg _ (PolynomialForm.d_relativeLift k n))

theorem map_δ_simplexClass (n : ℕ) (j : Fin (n + 2)) :
    ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom (simplexClass S (n + 1)) = 0 :=
  (congrArg (fun f : (polynomialForms k).obj (op ⦋n + 1⦌) ⟶ (tensorForms S).obj (op ⦋n⦌) =>
      f.hom.toAlgHom (PolynomialForm.relativeClass k (n + 1)))
    ((formsIncl S).naturality (SimplexCategory.δ j).op)).symm.trans
    ((congrArg ((formsIncl S).app (op ⦋n⦌)).hom.toAlgHom
      (PolynomialForm.pullback_relativeClass k n j)).trans (map_zero _))

theorem map_δ_simplexClassLift (n : ℕ) (j : Fin (n + 2)) :
    ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom (simplexClassLift S n) =
      if j = 0 then simplexClass S n else 0 := by
  refine (congrArg (fun f : (polynomialForms k).obj (op ⦋n + 1⦌) ⟶ (tensorForms S).obj (op ⦋n⦌) =>
      f.hom.toAlgHom (PolynomialForm.relativeLift k n))
    ((formsIncl S).naturality (SimplexCategory.δ j).op)).symm.trans ?_
  split_ifs with h
  · subst h
    exact congrArg ((formsIncl S).app (op ⦋n⦌)).hom.toAlgHom
      (PolynomialForm.pullback_zero_relativeLift k n)
  · exact (congrArg ((formsIncl S).app (op ⦋n⦌)).hom.toAlgHom
      (PolynomialForm.pullback_relativeLift_of_ne k h)).trans (map_zero _)

variable {n : ℕ}

/-- An operator that misses a vertex is the face opposite it after another. -/
theorem exists_comp_δ_eq {d : SimplexCategory} {θ : d ⟶ ⦋n + 1⦌} {j : Fin (n + 2)}
    (hj : j ∉ Set.range θ.toOrderHom) :
    ∃ θ' : d ⟶ ⦋n⦌, θ' ≫ SimplexCategory.δ j = θ := by
  choose f hf using fun l => Fin.exists_succAbove_eq (x := θ.toOrderHom l) (y := j)
    fun h => hj ⟨l, h⟩
  exact ⟨SimplexCategory.Hom.mk ⟨f, fun a b h => (Fin.strictMono_succAbove j).le_iff_le.1
      ((hf a).le.trans ((θ.toOrderHom.monotone h).trans (hf b).ge))⟩,
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hf))⟩

/-- A pullback of the element of `Δⁿ⁺¹` along an operator missing a vertex on whose face it
vanishes is zero. -/
theorem map_eq_zero_of_not_covers {T : Set (Fin (n + 2))}
    {c : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.carrier}
    (hc : ∀ j ∈ T, ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom c = 0)
    {d : SimplexCategoryᵒᵖ} {θ : d.unop ⟶ ⦋n + 1⦌} (hθ : ¬CoversVertices T θ) :
    ((tensorForms S).map θ.op).hom.toAlgHom c = 0 := by
  obtain ⟨j, hjT, hj⟩ := Set.not_subset.1 hθ
  obtain ⟨θ', rfl⟩ := exists_comp_δ_eq hj
  rw [op_comp, (tensorForms S).map_comp]
  exact (congrArg ((tensorForms S).map θ'.op).hom.toAlgHom (hc j hjT)).trans (map_zero _)

theorem map_simplexClass_of_not_covers {d : SimplexCategoryᵒᵖ} {θ : d.unop ⟶ ⦋n⦌}
    (h : ¬CoversVertices Set.univ θ) :
    ((tensorForms S).map θ.op).hom.toAlgHom (simplexClass S n) = 0 := by
  cases n with
  | zero => exact absurd (fun _ _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) h
  | succ m => exact map_eq_zero_of_not_covers (fun j _ => map_δ_simplexClass m j) h

section Pairing

variable {N : SimplicialObject AddCommGrpCat.{u}} {e : ℤ} {e' : ℤ}

theorem pairing_mem {d : SimplexCategoryᵒᵖ} {m : ℕ} (h : e' + n = e) (θ : d.unop ⟶ ⦋m⦌)
    {c : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier}
    (hc : c ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg (-(n : ℤ)))
    {x : ((tensorForms S).obj d).obj.carrier} (hx : x ∈ ((tensorForms S).obj d).obj.deg e) :
    ((tensorForms S).map θ.op).hom.toAlgHom c * x ∈ ((tensorForms S).obj d).obj.deg e' := by
  have := SetLike.mul_mem_graded (((tensorForms S).map θ.op).hom.map_mem hc) hx
  rwa [show -(n : ℤ) + e = e' by omega] at this

theorem d_pairing {d : SimplexCategoryᵒᵖ} {m : ℕ} {l : ℤ} (θ : d.unop ⟶ ⦋m⦌)
    {c : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier}
    (hc : c ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg l)
    {x : ((tensorForms S).obj d).obj.carrier} (hx : ((tensorForms S).obj d).obj.d x = 0) :
    ((tensorForms S).obj d).obj.d (((tensorForms S).map θ.op).hom.toAlgHom c * x) =
      ((tensorForms S).map θ.op).hom.toAlgHom (((tensorForms S).obj (op ⦋m⦌)).obj.d c) * x := by
  rw [((tensorForms S).obj d).obj.d_mul x (((tensorForms S).map θ.op).hom.map_mem hc), hx,
    mul_zero, smul_zero, add_zero]
  exact congrArg (· * x) (((tensorForms S).map θ.op).hom.map_d c).symm

theorem map_pairing {d d' : SimplexCategoryᵒᵖ} {m : ℕ} (g : d ⟶ d') (θ : d.unop ⟶ ⦋m⦌)
    (c : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier)
    (x : ((tensorForms S).obj d).obj.carrier) :
    ((tensorForms S).map g).hom.toAlgHom (((tensorForms S).map θ.op).hom.toAlgHom c * x) =
      ((tensorForms S).map (g.unop ≫ θ).op).hom.toAlgHom c *
        ((tensorForms S).map g).hom.toAlgHom x := by
  rw [map_mul, op_comp, (tensorForms S).map_comp]
  rfl

variable (g : N ⟶ cyclesObj (formsComplex S) e)

/-- The value of `g` as an element of `S ⊗ Ω(Δᵈ)`. -/
def cycleElement (d : SimplexCategoryᵒᵖ) :
    N.obj d →+ ((tensorForms S).obj d).obj.carrier :=
  AddMonoidHom.mk' (fun z => (g.app d z).1.1) fun a b =>
    congrArg (fun z : (cyclesObj (formsComplex S) e).obj d => z.1.1) (map_add (g.app d).hom a b)

theorem map_cycleElement {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') (z : N.obj d) :
    ((tensorForms S).map φ).hom.toAlgHom (cycleElement g d z) =
      cycleElement g d' (N.map φ z) :=
  (congrArg (fun z : (cyclesObj (formsComplex S) e).obj d' => z.1.1)
    (NatTrans.naturality_apply g φ z)).symm

/-- The cells of `Δⁿ` times coefficients, as cycles of degree lower by `n`. -/
def classPairing (n : ℕ) {e' : ℤ} (h : e' + n = e) :
    simplexCells N n Set.univ ⟶ cyclesObj (formsComplex S) e' :=
  desc
    (fun d θ => AddMonoidHom.mk'
      (fun z => ⟨⟨((tensorForms S).map θ.op).hom.toAlgHom (simplexClass S n) * cycleElement g d z,
          pairing_mem h θ (simplexClass_mem n) (g.app d z).1.2⟩,
        AddSubgroup.mem_iInf.2 (mem_cycles_formsComplex ((d_pairing θ (simplexClass_mem n)
          (d_val_cycle (g.app d z))).trans (by rw [d_simplexClass, map_zero, zero_mul])))⟩)
      fun a b => Subtype.ext (Subtype.ext (by
        change _ * cycleElement g d (a + b) = _ * cycleElement g d a + _ * cycleElement g d b
        rw [map_add, mul_add])))
    (fun d θ hθ => AddMonoidHom.ext fun z => Subtype.ext (Subtype.ext (by
      change ((tensorForms S).map θ.op).hom.toAlgHom (simplexClass S n) * _ = 0
      rw [map_simplexClass_of_not_covers hθ, zero_mul])))
    fun d d' φ θ z => Subtype.ext (Subtype.ext
      ((map_pairing φ θ _ _).trans (congrArg (_ * ·) (map_cycleElement g φ z))))

theorem classPairing_cell (h : e' + n = e) {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ⦋n⦌)
    (z : N.obj d) :
    ((classPairing g n h).app d (cell θ z)).1.1 =
      ((tensorForms S).map θ.op).hom.toAlgHom (simplexClass S n) * cycleElement g d z :=
  congrArg (fun z : (cyclesObj (formsComplex S) e').obj d => z.1.1) (desc_cell _ _ _ θ z)

/-- The cells outside the faces through the vertex `0` times coefficients. -/
def classLiftPairing (n : ℕ) {e' : ℤ} (h : e' + n = e) :
    simplexCells N (n + 1) {0}ᶜ ⟶ formsPart S e' :=
  desc
    (fun d θ => AddMonoidHom.mk'
      (fun z => ⟨((tensorForms S).map θ.op).hom.toAlgHom (simplexClassLift S n) *
        cycleElement g d z, pairing_mem h θ (simplexClassLift_mem n) (g.app d z).1.2⟩)
      fun a b => Subtype.ext (by
        change _ * cycleElement g d (a + b) = _ * cycleElement g d a + _ * cycleElement g d b
        rw [map_add, mul_add]))
    (fun d θ hθ => AddMonoidHom.ext fun z => Subtype.ext (by
      change ((tensorForms S).map θ.op).hom.toAlgHom (simplexClassLift S n) * _ = 0
      rw [map_eq_zero_of_not_covers
        (fun j hj => (map_δ_simplexClassLift n j).trans (if_neg hj)) hθ, zero_mul]))
    fun d d' φ θ z => Subtype.ext
      ((map_pairing φ θ _ _).trans (congrArg (_ * ·) (map_cycleElement g φ z)))

theorem classLiftPairing_cell (h : e' + n = e) {d : SimplexCategoryᵒᵖ}
    (θ : d.unop ⟶ ⦋n + 1⦌) (z : N.obj d) :
    ((classLiftPairing g n h).app d (cell θ z)).1 =
      ((tensorForms S).map θ.op).hom.toAlgHom (simplexClassLift S n) * cycleElement g d z :=
  congrArg (fun z : (formsPart S e').obj d => z.1) (desc_cell _ _ _ θ z)

theorem classLiftPairing_face (h : e' + n = e) (d : SimplexCategoryᵒᵖ)
    (a : (simplexCells N n Set.univ).obj d) :
    (classLiftPairing g n h).app d ((face N n).app d a) =
      ((classPairing g n h).app d a).1 := by
  let ψ : Carrier N (Set.univ : Set (Fin (n + 1))) d →+ (formsPart S e').obj d :=
    AddMonoidHom.mk' (fun a => ((classPairing g n h).app d a).1) fun a b =>
      congrArg (fun z : (cyclesObj (formsComplex S) e').obj d => z.1)
        (map_add ((classPairing g n h).app d).hom a b)
  refine DFunLike.congr_fun (carrier_hom_ext
    (f := ((face N n ≫ classLiftPairing g n h).app d).hom) (g := ψ) fun θ _ z => ?_) a
  refine Subtype.ext ((congrArg Subtype.val
    (congrArg ((classLiftPairing g n h).app d) (face_cell θ z))).trans ?_)
  refine (classLiftPairing_cell g h _ z).trans (Eq.trans ?_ (classPairing_cell g h θ z).symm)
  rw [op_comp, (tensorForms S).map_comp]
  exact congrArg (fun c => ((tensorForms S).map θ.op).hom.toAlgHom c * _)
    ((map_δ_simplexClassLift n 0).trans (if_pos rfl))

theorem d_classLiftPairing {e'' : ℤ} (h : e' + n = e) (h' : e'' + (n + 1 : ℕ) = e)
    (d : SimplexCategoryᵒᵖ) (x : (simplexCells N (n + 1) {0}ᶜ).obj d) :
    ((formsComplex S).d e' e'').app d ((classLiftPairing g n h).app d x) =
      ((classPairing g (n + 1) h').app d ((quotient N n).app d x)).1 := by
  let ψ : Carrier N ({0}ᶜ : Set (Fin (n + 2))) d →+ (formsPart S e'').obj d :=
    AddMonoidHom.mk' (fun a => ((quotient N n ≫ classPairing g (n + 1) h').app d a).1) fun a b =>
      congrArg (fun z : (cyclesObj (formsComplex S) e'').obj d => z.1)
        (map_add ((quotient N n ≫ classPairing g (n + 1) h').app d).hom a b)
  refine DFunLike.congr_fun (carrier_hom_ext
    (f := (((formsComplex S).d e' e'').app d).hom.comp ((classLiftPairing g n h).app d).hom)
    (g := ψ) fun θ _ z => Subtype.ext ?_) x
  refine (formsComplex_d_val (by omega) _).trans ?_
  refine ((congrArg _ (classLiftPairing_cell g h θ z)).trans
    (d_pairing θ (simplexClassLift_mem n) (d_val_cycle (g.app d z)))).trans ?_
  rw [d_simplexClassLift]
  exact ((congrArg (fun y => ((classPairing g (n + 1) h').app d y).1.1)
    (quotient_cell θ z)).trans (classPairing_cell g h' θ z)).symm

variable {g}

/-- If `g` is a Moore equivalence, `S` has no homology in negative degrees and `e ≤ 0`, then all
the suspensions of `g` by the classes of simplices are Moore equivalences. -/
theorem isMooreEquivalence_classPairing [Algebra ℚ k] (hg : IsMooreEquivalence g) (he : e ≤ 0)
    (hS : ∀ i : ℤ, i < 0 → ∀ a ∈ S.obj.deg i, S.obj.d a = 0 →
      ∃ b ∈ S.obj.deg (i + 1), S.obj.d b = a)
    (n : ℕ) {e' : ℤ} (h : e' + n = e) : IsMooreEquivalence (classPairing g n h) := by
  induction n generalizing e' with
  | zero =>
    obtain rfl : e = e' := by simpa using h.symm
    have key : classPairing g 0 h = collapse N ≫ g := simplexCells.hom_ext fun d θ _ z =>
      Subtype.ext (Subtype.ext ((classPairing_cell g h θ z).trans (by
        rw [show simplexClass S 0 = 1 from
          (congrArg ((formsIncl S).app (op ⦋0⦌)).hom.toAlgHom
            (PolynomialForm.relativeClass_zero k)).trans (map_one _), map_one, one_mul]
        exact congrArg (cycleElement g d) (show z = (collapse N).app d (cell θ z) from
          (desc_cell (B := N) (fun _ _ => AddMonoidHom.id _) _ _ θ z).symm))))
    exact key ▸ (isMooreEquivalence_collapse N).comp hg
  | succ n ih =>
    have h' : (e' + 1) + n = e := by push_cast at h ⊢; omega
    refine (isFillable_formsComplex S).isMooreEquivalence_of_exact rfl (face N n) (quotient N n)
      face_injective quotient_surjective quotient_eq_zero_iff
      (fun _ _ hx => isMooreNull_of_hasNoFaces hx) (classPairing g n h') _
      (classLiftPairing g n h') (classLiftPairing_face g h') (d_classLiftPairing g h' h)
      (ih h') fun b => ?_
    -- vertices have no homology in negative degrees
    let ι := (constIncl S).app (op ⦋0⦌)
    obtain ⟨a, ha⟩ := (DGModule.constIncl_zero_bijective (R := S)).2 b.1.1
    let a' : S.obj.carrier := (decompose S.obj.deg a e').1
    have ha' : ι.hom.toAlgHom a' = b.1.1 := by
      refine (CommDGAlgCat.map_decompose ι a e').trans ?_
      rw [ha]
      exact decompose_of_mem_same _ b.1.2
    obtain ⟨c, hc, hca⟩ := hS e' (by push_cast at h; omega) a' (decompose S.obj.deg a e').2
      ((DGModule.constIncl_zero_bijective (R := S)).1 ((ι.hom.map_d a').trans
        ((congrArg _ ha').trans ((d_val_cycle b).trans (map_zero ι.hom.toAlgHom).symm))))
    refine ⟨⟨ι.hom.toAlgHom c, ι.hom.map_mem hc⟩, Subtype.ext ?_⟩
    refine (formsComplex_d_val rfl _).trans ?_
    rw [← ha', ← hca]
    exact (ι.hom.map_d c).symm

end Pairing

end DerivedGeometry

end
