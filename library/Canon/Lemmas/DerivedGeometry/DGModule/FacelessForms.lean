import Canon.DerivedGeometry.DG.Algebra
import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsWeights
import Canon.Lemmas.DerivedGeometry.DGModule.LevelFibration

/-!
# Forms on a simplex that vanish on all faces, with coefficients in a module

For a semifree module `N` over `R`, the elements of `N ⊗ Ω(Δᵐ)` killed by every face form a dg
module over `R`.  Over a `ℚ`-algebra its homology in degree `j` is that of `N` in degree `j + m`:
the forms that vanish away from the face `0` are acyclic and restrict onto those of that face
that vanish on its boundary.

## Main definitions and results

* `DerivedGeometry.DGModule.levelModule N d`: the base change to `R ⊗ Ω(Δᵈ)` as an `R`-module.
* `DerivedGeometry.DGModule.faceless N m`: the elements killed by every face.
* `DerivedGeometry.DGModule.exists_faceZero_preimage`: lifting through the face `0`.
* `DerivedGeometry.DGModule.homologyVanishes_faceless`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject DirectSum

namespace DerivedGeometry

namespace DGModule

variable {k : Type u} [CommRing k]

section SubModule

variable {A : DGAlgCat.{u} k} (M : DGModule A) (S : Submodule A.carrier M.carrier)
  (hd : ∀ x ∈ S, M.d x ∈ S)
  (hdec : ∀ x ∈ S, ∃ s : Finset ℤ, ∃ y : ℤ → M.carrier,
    (∀ n, y n ∈ M.deg n ∧ y n ∈ S) ∧ ∑ n ∈ s, y n = x)

/-- A submodule that is stable under the differential and contains the homogeneous parts of its
elements, as a dg module. -/
noncomputable def subModule : DGModule A where
  carrier := S
  deg n := (M.deg n).comap S.subtype.toAddMonoidHom
  isInternal := by
    classical
    let ι : ∀ n, ((M.deg n).comap S.subtype.toAddMonoidHom) →+ M.deg n :=
      fun n => AddMonoidHom.mk' (fun x => ⟨x.1.1, x.2⟩) fun _ _ => rfl
    refine ⟨fun z w hzw => ?_, fun ⟨x, hx⟩ => ?_⟩
    · have key : ∀ z, DirectSum.coeAddMonoidHom M.deg (DirectSum.map ι z) =
          (DirectSum.coeAddMonoidHom _ z : S).1 := fun z => by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of n x =>
          rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
          rfl
        | add z w hz hw => simp only [map_add, hz, hw]; rfl
      refine (DirectSum.map_injective ι).2 (fun n x y h => ?_)
        (M.isInternal.injective ((key z).trans ((congrArg Subtype.val hzw).trans (key w).symm)))
      exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    · obtain ⟨s, y, hy, rfl⟩ := hdec x hx
      refine ⟨∑ n ∈ s, DirectSum.of _ n ⟨⟨y n, (hy n).2⟩, (hy n).1⟩, Subtype.ext ?_⟩
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      simp only [DirectSum.coeAddMonoidHom_of]
  smul_mem ha hx := M.smul_mem ha hx
  d := AddMonoidHom.mk' (fun x => ⟨M.d x.1, hd x.1 x.2⟩)
    fun x y => Subtype.ext (map_add M.d x.1 y.1)
  d_mem hx := M.d_mem hx
  d_d x := Subtype.ext (M.d_d x.1)
  d_smul x ha := Subtype.ext (M.d_smul x.1 ha)

end SubModule

variable {R : CommDGAlgCat.{u} k} (N : SemifreeModule R.obj)

/-- The base change to `R ⊗ Ω(Δᵈ)`, as a module over `R`. -/
noncomputable abbrev levelModule (d : SimplexCategoryᵒᵖ) : DGModule R.obj :=
  restrictScalars ((constIncl R).app d).hom (levelMod N d).toDGModule

variable {N} {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e)

variable (N) in
/-- Restriction along a map of simplices, between the modules over `R`. -/
noncomputable abbrev restrictModule : (levelModule N d).carrier →+ (levelModule N e).carrier :=
  restrictLevel f N

/-- Restriction is linear over `R`. -/
theorem restrictModule_smul (a : R.obj.carrier) (x : (levelModule N d).carrier) :
    restrictModule N f (a • x) = a • restrictModule N f x := by
  let φd : R.obj ⟶ levelAlg R d := ((constIncl R).app d).hom
  let φe : R.obj ⟶ levelAlg R e := ((constIncl R).app e).hom
  let x' : (levelMod N d).toDGModule.carrier := x
  have h₁ : restrictLevel f N (φd.toAlgHom a • x') =
      (levelAlgMap R f).toAlgHom (φd.toAlgHom a) • restrictLevel f N x' :=
    N.baseChangeMap_smul (levelAlgMap R f) _ x'
  have h₂ : (levelAlgMap R f).toAlgHom (φd.toAlgHom a) = φe.toAlgHom a :=
    congrArg (fun t : R.obj ⟶ levelAlg R e => t.toAlgHom a) (constIncl_levelAlgMap f)
  rw [h₂] at h₁
  exact h₁

/-- Restriction commutes with the differentials. -/
theorem restrictLevel_d (x : (levelMod N d).toDGModule.carrier) :
    restrictLevel f N ((levelMod N d).toDGModule.d x) =
      (levelMod N e).toDGModule.d (restrictLevel f N x) :=
  N.baseChangeMap_d _ (constIncl_levelAlgMap f) x

/-- Restrictions compose. -/
theorem restrictModule_restrictModule {e' : SimplexCategoryᵒᵖ} (g : e ⟶ e')
    (x : (levelModule N d).carrier) :
    restrictModule N g (restrictModule N f x) = restrictModule N (f ≫ g) x := by
  refine (N.baseChangeMap_comp (levelAlgMap R f) ((constIncl R).app e').hom
    (levelAlgMap R g) x).symm.trans ?_
  exact congrArg (fun χ : (tensorForms R).obj d ⟶ (tensorForms R).obj e' =>
    N.baseChangeMap _ ((constIncl R).app e').hom χ.hom x) ((tensorForms R).map_comp f g).symm

variable (N)

/-- The elements killed by every face; on a point, all. -/
noncomputable def facelessSubmodule (m : ℕ) :
    Submodule R.obj.carrier (levelModule N (op ⦋m⦌)).carrier :=
  match m with
  | 0 => ⊤
  | m + 1 =>
    { carrier := {x | ∀ j : Fin (m + 2), restrictModule N (SimplexCategory.δ j).op x = 0}
      add_mem' := fun {x y} hx hy j => by rw [map_add, hx j, hy j, add_zero]
      zero_mem' := fun j => map_zero _
      smul_mem' := fun a x hx j => by rw [restrictModule_smul, hx j, smul_zero] }

/-- The differential keeps the elements killed by every face. -/
theorem d_mem_facelessSubmodule {m : ℕ} {x : (levelModule N (op ⦋m⦌)).carrier}
    (hx : x ∈ facelessSubmodule N m) :
    (levelModule N (op ⦋m⦌)).d x ∈ facelessSubmodule N m := by
  cases m with
  | zero => trivial
  | succ m => exact fun j => (restrictLevel_d _ x).trans ((congrArg _ (hx j)).trans (map_zero _))

/-- The homogeneous parts of an element killed by every face are killed by every face. -/
theorem component_mem_facelessSubmodule {m : ℕ} {x : (levelModule N (op ⦋m⦌)).carrier}
    (hx : x ∈ facelessSubmodule N m) (n : ℤ) :
    (levelModule N (op ⦋m⦌)).component n x ∈ facelessSubmodule N m := by
  cases m with
  | zero => trivial
  | succ m =>
    intro j
    have key : ∀ y : (levelModule N (op ⦋m + 1⦌)).carrier,
        restrictModule N (SimplexCategory.δ j).op ((levelModule N (op ⦋m + 1⦌)).component n y) =
          (levelModule N (op ⦋m⦌)).component n (restrictModule N (SimplexCategory.δ j).op y) := by
      intro y
      induction y using DGModule.induction_on with
      | h₀ => simp only [map_zero]
      | hadd y z hy hz => simp only [map_add, hy, hz]
      | hmem l y hy =>
        have hy' : restrictModule N (SimplexCategory.δ j).op y ∈
            (levelModule N (op ⦋m⦌)).deg l := N.baseChangeMap_mem _ hy
        rcases eq_or_ne l n with rfl | hln
        · rw [component_of_mem hy]
          exact (component_of_mem hy').symm
        · rw [component_of_mem_ne hy hln, map_zero]
          exact (component_of_mem_ne hy' hln).symm
    rw [key x, hx j, map_zero]

/-- The elements of `N ⊗ Ω(Δᵐ)` killed by every face, as a dg module over `R`. -/
noncomputable def faceless (m : ℕ) : DGModule R.obj :=
  subModule (levelModule N (op ⦋m⦌)) (facelessSubmodule N m) (fun _ => d_mem_facelessSubmodule N)
    fun x hx => by
      classical
      let _ := (levelModule N (op ⦋m⦌)).isInternal.chooseDecomposition
      exact ⟨(decompose (levelModule N (op ⦋m⦌)).deg x).support,
        fun n => (levelModule N (op ⦋m⦌)).component n x,
        fun n => ⟨component_mem _ n x, component_mem_facelessSubmodule N hx n⟩,
        DirectSum.sum_support_decompose _ x⟩

variable {N}

/-- Forms with coefficients given compatibly on all faces extend, keeping the degree. -/
theorem exists_formsPart_faces_eq {n : ℕ} {m : ℤ} {x : Fin (n + 2) → formsPart R m _⦋n⦌}
    (hx : IsSphere x) : ∃ b : formsPart R m _⦋n + 1⦌, ∀ j, (formsPart R m).δ j b = x j := by
  obtain ⟨y, hy⟩ := PolynomialForm.exists_pullback_eq (S := R.obj.carrier) (k := k)
    (x := fun j => formsCoefficients R n (x j).1) (by
      cases n with
      | zero => trivial
      | succ l =>
        intro a b hab
        exact (formsCoefficients_δ R a _).symm.trans ((congrArg (fun z => formsCoefficients R l z.1)
          (hx a b hab)).trans (formsCoefficients_δ R b _)))
  obtain ⟨b, rfl⟩ := (formsCoefficients R (n + 1)).surjective y
  refine ⟨⟨_, (decompose ((tensorForms R).obj (op ⦋n + 1⦌)).obj.deg b m).2⟩,
    fun j => Subtype.ext ?_⟩
  refine (CommDGAlgCat.map_decompose ((tensorForms R).map (SimplexCategory.δ j).op) b m).trans ?_
  rw [(formsCoefficients R n).injective ((formsCoefficients_δ R j b).trans (hy j)),
    decompose_of_mem_same _ (x j).2]

/-- An element killed by every face is the face `0` of one whose other faces vanish. -/
theorem exists_faceZero_preimage {m : ℕ} {l : ℤ} {x : (levelModule N (op ⦋m⦌)).carrier}
    (hxl : x ∈ (levelModule N (op ⦋m⦌)).deg l) (hx : x ∈ facelessSubmodule N m) :
    ∃ y ∈ (levelModule N (op ⦋m + 1⦌)).deg l, restrictLevel (SimplexCategory.δ 0).op N y = x ∧
      ∀ j : Fin (m + 2), j ≠ 0 → restrictLevel (SimplexCategory.δ j).op N y = 0 := by
  classical
  let c : N.basis →₀ (levelAlg R (op ⦋m⦌)).carrier := x
  let u (i : N.basis) : Fin (m + 2) → formsPart R (l - N.degree i) _⦋m⦌ :=
    Function.update 0 0 ⟨c i, hxl i⟩
  have hu : ∀ i, IsSphere (u i) := by
    intro i
    cases m with
    | zero => trivial
    | succ m =>
      have h : ∀ (q : Fin (m + 3)) (p : Fin (m + 2)),
          (formsPart R (l - N.degree i)).δ p (u i q) = 0 := by
        intro q p
        rcases eq_or_ne q 0 with rfl | hq
        · rw [show u i 0 = ⟨c i, hxl i⟩ from Function.update_self ..]
          exact Subtype.ext (congrArg (fun z : N.basis →₀ (levelAlg R (op ⦋m⦌)).carrier => z i)
            (hx p))
        · rw [show u i q = 0 from Function.update_of_ne hq ..]
          exact map_zero _
      exact fun a b _ => (h _ _).trans (h _ _).symm
  choose b hb using fun i => exists_formsPart_faces_eq (hu i)
  let y : N.basis →₀ (levelAlg R (op ⦋m + 1⦌)).carrier :=
    ∑ i ∈ c.support, Finsupp.single i (b i).1
  have hy : ∀ i, y i = if i ∈ c.support then (b i).1 else 0 := fun i => by
    simp only [y, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' c.support i]
  refine ⟨y, fun (i : N.basis) => ?_, Finsupp.ext fun (i : N.basis) => ?_,
    fun j hj => Finsupp.ext fun (i : N.basis) => ?_⟩
  · show y i ∈ (levelAlg R (op ⦋m + 1⦌)).deg (l - N.degree i)
    rw [hy]
    split_ifs
    exacts [(b i).2, zero_mem _]
  · show (levelAlgMap R (SimplexCategory.δ 0).op).toAlgHom (y i) = c i
    rw [hy]
    split_ifs with h
    · exact (congrArg Subtype.val ((hb i 0).trans (Function.update_self ..)) :)
    · rw [map_zero, Finsupp.notMem_support_iff.1 h]
  · show (levelAlgMap R (SimplexCategory.δ j).op).toAlgHom (y i) = 0
    rw [hy]
    split_ifs with h
    · exact (congrArg Subtype.val ((hb i j).trans (Function.update_of_ne hj ..)) :)
    · exact map_zero _

/-- The ground ring is the algebra of forms on a point. -/
theorem forms_point_bijective :
    Function.Bijective (algebraMap k (PolynomialForm k 0)) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k),
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) (PolynomialForm k 0) b] at h
    exact MvPolynomial.C_injective (Fin 0) k ((ExteriorAlgebra.algebraMap_inj _ _ _).1 h)
  · induction x using PolynomialForm.induction' with
    | hmap p =>
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) (R := k) p
      exact ⟨c, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) _ c⟩
    | hdt i => exact i.elim0
    | hmul a b ha hb =>
      obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb
      exact ⟨a' * b', map_mul _ _ _⟩
    | hadd a b ha hb =>
      obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩

/-- The constants are the forms on a point. -/
theorem constIncl_zero_bijective :
    Function.Bijective ((constIncl R).app (op ⦋0⦌)).hom.toAlgHom := by
  let e : k ≃ₗ[k] PolynomialForm k 0 := LinearEquiv.ofBijective
    (Algebra.linearMap k (PolynomialForm k 0)) (forms_point_bijective (k := k))
  let φ : R.obj.carrier ≃ₗ[k] ((tensorForms R).obj (op ⦋0⦌)).obj.carrier :=
    ((TensorProduct.rid k R.obj.carrier).symm.trans
      (TensorProduct.congr (LinearEquiv.refl k R.obj.carrier) e)).trans
        (formsCoefficients R 0).symm
  have h : ⇑((constIncl R).app (op ⦋0⦌)).hom.toAlgHom = φ := funext fun a => by
    refine (formsCoefficients R 0).injective (Eq.trans ?_ (LinearEquiv.apply_symm_apply _ _).symm)
    exact (congrArg (fun w : PolynomialForm k 0 => a ⊗ₜ[k] w)
      (map_one (algebraMap k (PolynomialForm k 0)))).symm
  rw [h]
  exact φ.bijective

variable (N)

/-- On a point the homology is that of the module. -/
theorem homologyVanishes_faceless_zero {j : ℤ} (h : N.toDGModule.HomologyVanishes j) :
    (faceless N 0).HomologyVanishes j := by
  rintro ⟨x, hx₀⟩ ⟨hxj, hdx⟩
  have hφ := constIncl_zero_bijective (R := R)
  let φ : R.obj ⟶ levelAlg R (op ⦋0⦌) := ((constIncl R).app (op ⦋0⦌)).hom
  let c : N.basis →₀ (levelAlg R (op ⦋0⦌)).carrier := x
  choose g hg using fun a : (levelAlg R (op ⦋0⦌)).carrier =>
    (show ∃ r : R.obj.carrier, φ.toAlgHom r = a from hφ.2 a)
  have hg0 : g 0 = 0 := hφ.1 ((hg 0).trans (map_zero _).symm)
  let z : N.basis →₀ R.obj.carrier := c.mapRange g hg0
  have hz : N.toBaseChange φ z = c := Finsupp.ext fun i => hg (c i)
  have hzj : z ∈ N.degSubgroup j := fun (i : N.basis) => by
    have h1 : φ.toAlgHom (g (c i)) ∈ (levelAlg R (op ⦋0⦌)).deg (j - N.degree i) :=
      (hg (c i)).symm ▸ hxj i
    have h2 : φ.toAlgHom ↑(decompose R.obj.deg (g (c i)) (j - N.degree i)) =
        φ.toAlgHom (g (c i)) :=
      (CommDGAlgCat.map_decompose ((constIncl R).app (op ⦋0⦌)) _ _).trans
        (decompose_of_mem_same _ h1)
    show g (c i) ∈ R.obj.deg (j - N.degree i)
    rw [← hφ.1 h2]
    exact Subtype.property _
  have hinj : Function.Injective (N.toBaseChange φ) :=
    Finsupp.mapRange_injective φ.toAlgHom (map_zero _) hφ.1
  have hdz : N.toDGModule.d z = 0 := hinj <| by
    refine (N.toBaseChange_d φ z).trans ?_
    exact (congrArg _ hz).trans ((congrArg Subtype.val hdx).trans (map_zero _).symm)
  obtain ⟨w, hw, hdw⟩ := h ⟨hzj, hdz⟩
  refine ⟨⟨N.toBaseChange φ w, trivial⟩, N.toBaseChange_mem φ hw, Subtype.ext ?_⟩
  exact (N.toBaseChange_d φ w).symm.trans ((congrArg (N.toBaseChange φ) hdw).trans hz)

variable [Algebra ℚ k]

/-- **The forms killed by every face compute the homology shifted by the dimension.** -/
theorem homologyVanishes_faceless (m : ℕ) {j : ℤ}
    (h : N.toDGModule.HomologyVanishes (j + m)) : (faceless N m).HomologyVanishes j := by
  induction m generalizing j with
  | zero => exact homologyVanishes_faceless_zero N (by simpa using h)
  | succ m ih =>
    rintro ⟨x, hx⟩ ⟨hxj, hdx⟩
    obtain ⟨y, hy, hy₀, hdy⟩ := (levelMod N (op ⦋m + 1⦌)).exists_kernel_primitive
      (fun q : {q : Fin (m + 2) // q ≠ 0} => levelAlgMap R (SimplexCategory.δ q.1).op)
      (fun l a ha ha₀ hda => by
        obtain ⟨c, hc, hc₀, hdc⟩ :=
          exists_horn_primitive R 0 ha (fun q hq => ha₀ ⟨q, hq⟩) hda
        exact ⟨c, hc, fun q => hc₀ q.1 q.2, hdc⟩)
      (n := j + 1) (x := x) (by rw [add_sub_cancel_right]; exact hxj)
      (fun i q => congrArg (fun z : N.basis →₀ (levelAlg R (op ⦋m⦌)).carrier => z i) (hx q.1))
      (congrArg Subtype.val hdx)
    let y' : (levelModule N (op ⦋m + 1⦌)).carrier := y
    have hy' : ∀ q : Fin (m + 2), q ≠ 0 → restrictModule N (SimplexCategory.δ q).op y' = 0 :=
      fun q hq => Finsupp.ext fun i => hy₀ i ⟨q, hq⟩
    let w : (levelModule N (op ⦋m⦌)).carrier := restrictModule N (SimplexCategory.δ 0).op y'
    have hw : w ∈ facelessSubmodule N m := by
      cases m with
      | zero => trivial
      | succ m =>
        intro l
        have hθ : (SimplexCategory.δ (0 : Fin (m + 3))).op ≫ (SimplexCategory.δ l).op =
            (SimplexCategory.δ l.succ).op ≫ (SimplexCategory.δ (0 : Fin (m + 2))).op := by
          rw [← op_comp, ← op_comp, SimplexCategory.δ_comp_δ (Fin.zero_le l), Fin.castSucc_zero]
        refine (restrictModule_restrictModule _ _ y').trans
          ((congrArg (fun θ => restrictModule N θ y') hθ).trans
            ((restrictModule_restrictModule _ _ y').symm.trans ?_))
        rw [hy' _ (Fin.succ_ne_zero l), map_zero]
    have hwdeg : w ∈ (levelModule N (op ⦋m⦌)).deg (j + 1) := N.baseChangeMap_mem _ hy
    obtain ⟨⟨v, hv⟩, hvdeg, hdv⟩ := ih (j := j + 1)
      (by rwa [show j + 1 + (m : ℤ) = j + ((m + 1 : ℕ) : ℤ) by push_cast; ring])
      (show (⟨w, hw⟩ : (faceless N m).carrier) ∈ (faceless N m).cycles (j + 1) from
        ⟨hwdeg, Subtype.ext ((restrictLevel_d _ y').symm.trans
          ((congrArg _ hdy).trans (hx 0)))⟩)
    obtain ⟨V, hV, hV0, hVq⟩ := exists_faceZero_preimage hvdeg hv
    let V' : (levelModule N (op ⦋m + 1⦌)).carrier := (levelModule N (op ⦋m + 1⦌)).d V
    have hV' : V' ∈ (levelModule N (op ⦋m + 1⦌)).deg (j + 1) := by
      have h' := (levelModule N (op ⦋m + 1⦌)).d_mem hV
      rwa [add_sub_cancel_right] at h'
    have hVd : ∀ q : Fin (m + 2), restrictModule N (SimplexCategory.δ q).op V' =
        (levelModule N (op ⦋m⦌)).d (restrictModule N (SimplexCategory.δ q).op V) := fun q =>
      restrictLevel_d _ V
    have hdv' : (levelModule N (op ⦋m⦌)).d v = w := congrArg Subtype.val hdv
    have hmem : y' - V' ∈ facelessSubmodule N (m + 1) := fun q => by
      refine (map_sub (restrictModule N (SimplexCategory.δ q).op) y' V').trans
        (sub_eq_zero.2 (Eq.trans ?_ (hVd q).symm))
      rcases eq_or_ne q 0 with rfl | hq
      · exact hdv'.symm.trans (congrArg (levelModule N (op ⦋m⦌)).d hV0).symm
      · exact (hy' q hq).trans
          ((congrArg (levelModule N (op ⦋m⦌)).d (hVq q hq)).trans (map_zero _)).symm
    have hdeg : y' - V' ∈ (levelModule N (op ⦋m + 1⦌)).deg (j + 1) :=
      AddSubgroup.sub_mem _ (show y' ∈ (levelModule N (op ⦋m + 1⦌)).deg (j + 1) from hy) hV'
    refine ⟨⟨y' - V', hmem⟩, hdeg, Subtype.ext ?_⟩
    refine (map_sub (levelModule N (op ⦋m + 1⦌)).d y' _).trans ?_
    rw [(levelModule N (op ⦋m + 1⦌)).d_d, sub_zero]
    exact hdy

end DGModule

end DerivedGeometry
