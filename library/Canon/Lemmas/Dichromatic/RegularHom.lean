/-
Morphisms out of the regular object of the centre of Vec_G.
-/
import Canon.Lemmas.Dichromatic.ColourObject
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterLines

/-!
# The regular object represents the underlying space

A morphism of the centre from the regular object `G × G` to an object `Y` is determined by, and
freely given by, its values at the basis vectors `(1, y)`: the space of morphisms is the space
`k ^ (basis of Y)`.  For an object of degree `1` the same holds for the functions on `G`, a
retract of the regular object by the projection on `y = 1`.

## Main results

* `Dichromatic.finrank_hom_kirbyObj`, `Dichromatic.finrank_hom_regObject`.
* `Dichromatic.regObjectIncl_comp_proj`, `Dichromatic.regObjectProj_comp_incl`: the retract.
-/

universe u

open CategoryTheory MonoidalCategory
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter groupCohomology

namespace Dichromatic

variable {k : Type u} [CommRing k] {G : Type} [Group G]

/-- Indicators of equivalent propositions agree. -/
private theorem indicator_congr {a b : Prop} {da : Decidable a} {db : Decidable b} (h : a ↔ b) :
    @ite k a da 1 0 = @ite k b db 1 0 :=
  @if_congr k a b da db 1 0 1 0 h rfl rfl

section LineMatrix

variable (X : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))

/-- With trivial cocycle the matrices at lines are multiplicative. -/
theorem centerLineMat_mul_one_cocycle (g h : G) :
    centerLineMat X (g * h) = centerLineMat X g * centerLineMat X h := by
  classical
  refine Matrix.ext fun i j => ?_
  have e := congrArg (fun f => mat f (i, (PUnit.unit, PUnit.unit))
    ((PUnit.unit, PUnit.unit), j))
    (halfBraiding_tensor X (single k (1 : mulCocycles₃ G kˣ) g) (single k 1 h))
  have hl := mat_halfBraiding X (single k (1 : mulCocycles₃ G kˣ) g ⊗ single k 1 h) i
    (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) j
  simp only [if_true] at hl
  refine (hl.symm.trans e).trans ?_
  refine (mat_associator_inv_comp _ _ _ _ _ _).trans ?_
  refine (congrArg (_ * ·) (mat_comp_tensor₃_apply (single k (1 : mulCocycles₃ G kˣ) g)
    ((forget (VecG k (1 : mulCocycles₃ G kˣ))).obj X) (single k 1 h) _ _ _ _)).trans ?_
  simp only [Fintype.sum_unique, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) (mat_associator_hom_comp _ _ _ _ _ _))).trans ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) (congrArg (_ * ·)
    (mat_comp_associator_inv _ _ _ _ _ _)))).trans ?_
  refine (congrArg (_ * ·) (congrArg₂ (· * ·)
    (mat_whiskerRight_single (halfBraiding X (single k (1 : mulCocycles₃ G kˣ) g)).hom h
      (i, PUnit.unit) (PUnit.unit, a) _ _)
    (congrArg (_ * ·) (congrArg (· * _)
      (mat_single_whiskerLeft g (halfBraiding X (single k (1 : mulCocycles₃ G kˣ) h)).hom _ _
        (a, PUnit.unit) (PUnit.unit, j)))))).trans ?_
  simp [centerLineMat]

/-- With trivial cocycle the matrix at the unit line is the identity. -/
theorem centerLineMat_one_cocycle : centerLineMat X 1 = 1 := by
  classical
  refine Matrix.ext fun i j => ?_
  rw [centerLineMat_one_apply, Matrix.one_apply]
  simp [lineNorm]

/-- The matrix at the line of degree `g` conjugates degrees by `g`. -/
theorem centerLineMat_eq_zero {g : G} {i j : centerι X}
    (h : centerDeg X i * g ≠ g * centerDeg X j) : centerLineMat X g i j = 0 :=
  mat_eq_zero (halfBraiding X (single k (1 : mulCocycles₃ G kˣ) g)).hom
    (i := (i, PUnit.unit)) (j := (PUnit.unit, j)) h

end LineMatrix

variable [Fintype G] [DecidableEq G]

/-- The half-braiding of the regular object with `U` permutes the bases. -/
theorem isBasisMap_halfBraiding_kirbyObj (U : VecG k (1 : mulCocycles₃ G kˣ)) :
    IsBasisMap (halfBraiding (kirbyObj k G) U).hom
      (fun p : (G × G) × U.ι => (p.2, p.1.1 * U.deg p.2, (U.deg p.2)⁻¹ * p.1.2 * U.deg p.2)) := by
  have hreg : IsBasisMap (regSwap U).hom (regEquiv U) := fun i j => by
    rw [regSwap, monoIso_hom, mat_mono_apply]
    simp
  have had : IsBasisMap (adSwap U).hom (adEquiv U) := fun i j => by
    rw [adSwap, monoIso_hom, mat_mono_apply]
    simp
  exact (isBasisMap_associator (regObj k G) (adObj k G) U).comp ((had.whiskerLeft (regObj k G)).comp
    ((IsBasisMap.inv (f := α_ (regObj k G) U (adObj k G))
        (isBasisMap_associator (regObj k G) U (adObj k G))).comp
      ((hreg.whiskerRight (adObj k G)).comp (isBasisMap_associator U (regObj k G) (adObj k G)))))

/-- A composite with the half-braiding of the regular object on the left. -/
theorem mat_halfBraiding_kirbyObj_comp (U : VecG k (1 : mulCocycles₃ G kˣ))
    {W : VecG k (1 : mulCocycles₃ G kˣ)}
    (f : U ⊗ (forget (VecG k (1 : mulCocycles₃ G kˣ))).obj (kirbyObj k G) ⟶ W)
    (g y : G) (u : U.ι) (l : W.ι) :
    mat ((halfBraiding (kirbyObj k G) U).hom ≫ f) ((g, y), u) l =
      mat f (u, g * U.deg u, (U.deg u)⁻¹ * y * U.deg u) l := by
  refine (mat_comp_apply _ _ _ _).trans
    ((Finset.sum_eq_single (u, g * U.deg u, (U.deg u)⁻¹ * y * U.deg u) ?_ ?_).trans ?_)
  · intro q _ hq
    exact (congrArg (· * _) ((isBasisMap_halfBraiding_kirbyObj U ((g, y), u) q).trans
      (if_neg (Ne.symm hq)))).trans (zero_mul _)
  · exact fun h => absurd (Finset.mem_univ _) h
  · refine (congrArg (· * _) ((isBasisMap_halfBraiding_kirbyObj U ((g, y), u) _).trans
      (if_pos rfl))).trans (one_mul _)

/-- A morphism of the centre out of the regular object, entrywise. -/
theorem mat_hom_kirbyObj {Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}
    (f : kirbyObj k G ⟶ Y) (x y : G) (j : centerι Y) :
    mat ((forget (VecG k (1 : mulCocycles₃ G kˣ))).map f) (x, y) j =
      ∑ i : centerι Y, mat ((forget (VecG k (1 : mulCocycles₃ G kˣ))).map f)
        ((1 : G), x * y * x⁻¹) i * centerLineMat Y x i j := by
  classical
  have h := congrArg (fun e => mat e (((1 : G), x * y * x⁻¹), PUnit.unit) (PUnit.unit, j))
    (halfBraiding_comm f (single k (1 : mulCocycles₃ G kˣ) x))
  have hR := (mat_halfBraiding_kirbyObj_comp (single k (1 : mulCocycles₃ G kˣ) x)
    (single k (1 : mulCocycles₃ G kˣ) x ◁ (forget (VecG k (1 : mulCocycles₃ G kˣ))).map f)
    1 (x * y * x⁻¹) PUnit.unit (PUnit.unit, j))
  refine Eq.trans ?_ ((hR.symm.trans h.symm).trans ?_)
  · refine Eq.trans ?_ (mat_single_whiskerLeft x _ _ _ _ _).symm
    have hp : ((1 * x, x⁻¹ * (x * y * x⁻¹) * x) : G × G) = (x, y) :=
      Prod.ext (one_mul x) (show x⁻¹ * (x * y * x⁻¹) * x = y by group)
    exact (congrArg (fun p : G × G =>
      mat ((forget (VecG k (1 : mulCocycles₃ G kˣ))).map f) p j) hp).symm
  · refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (Fintype.sum_unique (ι := PUnit) _).trans ?_
    exact congrArg (· * _) (mat_whiskerRight_single _ x _ i _ _)

/-- The matrix of the morphism with given values at the vectors `(1, y)`. -/
noncomputable def kirbyHomMat (Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))
    (v : centerι Y → k) : Matrix (G × G) (centerι Y) k :=
  Matrix.of fun p j => ∑ i : centerι Y,
    if centerDeg Y i = p.1 * p.2 * p.1⁻¹ then v i * centerLineMat Y p.1 i j else 0

/-- The morphism out of the regular object with given values at the vectors `(1, y)`. -/
noncomputable def kirbyHom (Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))
    (v : centerι Y → k) : kirbyObj k G ⟶ Y :=
  DrinfeldCenter.homMk
    (ofMat (X := (forget (VecG k (1 : mulCocycles₃ G kˣ))).obj (kirbyObj k G))
      (kirbyHomMat Y v) (by
        rintro ⟨(g : G), (y : G)⟩ j h
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · rw [centerLineMat_eq_zero Y (fun e => h ?_), mul_zero]
          change (1 : G) * y = centerDeg Y j
          change centerDeg Y i * g = g * centerDeg Y j at e
          change centerDeg Y i = g * y * g⁻¹ at hi
          rw [hi, inv_mul_cancel_right] at e
          rw [one_mul]
          exact mul_left_cancel e
        · rfl))
    (fun U => by
      classical
      have hq : ∀ (c : (forget (VecG k (1 : mulCocycles₃ G kˣ))).obj (kirbyObj k G) ⟶
            (forget (VecG k (1 : mulCocycles₃ G kˣ))).obj Y)
          (hc : ∀ (g y : G) (a : centerι Y), mat c (g, y) a = kirbyHomMat Y v (g, y) a),
          c ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding (kirbyObj k G) U).hom ≫ U ◁ c := by
        intro c hc
        apply VecG.hom_ext
        rintro ⟨⟨(g : G), (y : G)⟩, u⟩ ⟨u', j⟩
        refine Eq.trans ?_ (mat_halfBraiding_kirbyObj_comp U (U ◁ c) g y u (u', j)).symm
        refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
        refine Eq.trans ?_ (mat_whiskerLeft_apply U c u u' _ j).symm
        have hw : ∀ (a : centerι Y) (b : U.ι), mat (c ▷ U) ((g, y), u) (a, b) =
            kirbyHomMat Y v (g, y) a * if u = b then 1 else 0 := fun a b =>
          (mat_whiskerRight_apply c U (g, y) a u b).trans (congrArg (· * _) (hc g y a))
        refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          congrArg (· * _) (hw a b)).trans ?_
        refine Eq.trans ?_ (congrArg (_ * ·) (hc _ _ j)).symm
        simp only [mat_halfBraiding]
        by_cases huu : u = u'
        · subst huu
          change (∑ a, ∑ b, kirbyHomMat Y v (g, y) a * (if u = b then 1 else 0) *
            (if b = u then centerLineMat Y (U.deg b) a j else 0)) =
            (if u = u then 1 else 0) *
              kirbyHomMat Y v (g * U.deg u, (U.deg u)⁻¹ * y * U.deg u) j
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one,
            one_mul]
          simp only [kirbyHomMat, Matrix.of_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcyc : g * U.deg u * ((U.deg u)⁻¹ * y * U.deg u) * (g * U.deg u)⁻¹ =
              g * y * g⁻¹ := by
            group
          simp only [hcyc]
          split_ifs with hi
          · rw [centerLineMat_mul_one_cocycle, Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
          · exact Finset.sum_eq_zero fun a _ => zero_mul _
        · rw [if_neg huu, zero_mul]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hb : u = b
          · subst hb
            rw [if_neg huu, mul_zero]
          · rw [if_neg hb, mul_zero, zero_mul]
      exact hq _ fun _ _ _ => rfl)

variable (k G) in
/-- `regCenter`, the functions on `G`, as an object of the type `DrinfeldCenter (VecG k 1)`. -/
noncomputable def regObject : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)) :=
  regCenter k G

/-- The inclusion `g ↦ (g, 1)` of the functions on `G` into the regular object. -/
noncomputable def regObjectIncl : regObject k G ⟶ kirbyObj k G :=
  DrinfeldCenter.homMk
    (ofMat (X := regObj k G)
      (Y := (forget (VecG k (1 : mulCocycles₃ G kˣ))).obj (kirbyObj k G))
      (Matrix.of fun (g : G) (p : G × G) => if (g, (1 : G)) = p then 1 else 0)
      (fun g p h => if_neg fun e => h (by
        change (1 : G) = (1 : G) * (show G × G from p).2
        rw [← e, one_mul])))
    (fun U => by
      classical
      have hi : ∀ (c : regObj k G ⟶ (forget (VecG k (1 : mulCocycles₃ G kˣ))).obj (kirbyObj k G))
          (hc : IsBasisMap c fun g : G => (g, (1 : G))),
          c ▷ U ≫ (halfBraiding (kirbyObj k G) U).hom = (regSwap U).hom ≫ U ◁ c := by
        intro c hc
        have hreg : IsBasisMap (regSwap U).hom (regEquiv U) := fun i j => by
          rw [regSwap, monoIso_hom, mat_mono_apply]
          simp
        apply VecG.hom_ext
        intro p q
        refine ((hc.whiskerRight U).comp (isBasisMap_halfBraiding_kirbyObj U) p q).trans
          (Eq.trans ?_ ((hreg.comp (hc.whiskerLeft U)) p q).symm)
        congr 2
        obtain ⟨(g : G), u⟩ := p
        change (u, g * U.deg u, (U.deg u)⁻¹ * 1 * U.deg u) = (u, g * U.deg u, (1 : G))
        simp
      exact hi _ fun _ _ => rfl)

/-- The projection `(g, y) ↦ g` for `y = 1` of the regular object onto the functions on `G`. -/
noncomputable def regObjectProj : kirbyObj k G ⟶ regObject k G :=
  DrinfeldCenter.homMk
    (ofMat (X := (forget (VecG k (1 : mulCocycles₃ G kˣ))).obj (kirbyObj k G))
      (Y := regObj k G)
      (Matrix.of fun (p : G × G) (g : G) => if p = (g, (1 : G)) then 1 else 0)
      (fun p g h => if_neg fun e => h (by
        change (1 : G) * (show G × G from p).2 = (1 : G)
        rw [e, one_mul])))
    (fun U => by
      classical
      have hq : ∀ (c : (forget (VecG k (1 : mulCocycles₃ G kˣ))).obj (kirbyObj k G) ⟶ regObj k G)
          (hc : ∀ g y h : G, mat c (g, y) h = if g = h ∧ y = 1 then 1 else 0),
          c ▷ U ≫ (regSwap U).hom = (halfBraiding (kirbyObj k G) U).hom ≫ U ◁ c := by
        intro c hc
        apply VecG.hom_ext
        rintro ⟨⟨(g : G), (y : G)⟩, u⟩ ⟨u', (h : G)⟩
        refine Eq.trans ?_ (mat_halfBraiding_kirbyObj_comp U (U ◁ c) g y u (u', h)).symm
        rw [mat_comp_regSwap_hom]
        refine (mat_whiskerRight_apply c U (g, y) (h * (U.deg u')⁻¹) u u').trans ?_
        refine Eq.trans ?_ (mat_whiskerLeft_apply U c u u' _ h).symm
        rw [hc, hc]
        by_cases huu : u = u'
        · subst huu
          rw [if_pos rfl, mul_one, one_mul]
          refine if_congr (and_congr (eq_mul_inv_iff_mul_eq) ?_) rfl rfl
          constructor
          · rintro rfl
            simp
          · intro h1
            rw [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h1
            exact h1
        · rw [if_neg huu, mul_zero, zero_mul]
      refine hq _ fun g y h => ?_
      change (if (g, y) = (h, (1 : G)) then (1 : k) else 0) = _
      simp only [Prod.mk_inj])

/-- The functions on `G` are a retract of the regular object. -/
theorem regObjectIncl_comp_proj : (regObjectIncl : regObject k G ⟶ kirbyObj k G) ≫
    regObjectProj = 𝟙 _ := by
  classical
  apply DrinfeldCenter.hom_ext
  apply VecG.hom_ext
  intro g h
  refine (congrArg (fun e => mat e g h) ((forget (VecG k (1 : mulCocycles₃ G kˣ))).map_comp
    regObjectIncl regObjectProj)).trans ?_
  refine (mat_comp_apply _ _ g h).trans ?_
  change G at g h
  refine (Finset.sum_eq_single ((g, 1) : G × G) ?_ ?_).trans ?_
  · intro p _ hp
    rw [show mat ((forget (VecG k (1 : mulCocycles₃ G kˣ))).map
      (regObjectIncl : regObject k G ⟶ kirbyObj k G)) g p = 0 from if_neg (Ne.symm hp), zero_mul]
  · exact fun hn => absurd (Finset.mem_univ _) hn
  · refine Eq.trans ?_ (mat_id_apply (regObj k G) g h).symm
    change (if (g, (1 : G)) = (g, 1) then (1 : k) else 0) *
      (if (g, (1 : G)) = (h, 1) then (1 : k) else 0) = _
    rw [if_pos rfl, one_mul]
    exact indicator_congr ⟨fun e => congrArg Prod.fst e, fun e => by rw [e]⟩

/-- The idempotent of the retract is the projection onto `y = 1`. -/
theorem regObjectProj_comp_incl : (regObjectProj : kirbyObj k G ⟶ regObject k G) ≫
    regObjectIncl = kirbyProj k G false := by
  classical
  apply DrinfeldCenter.hom_ext
  apply VecG.hom_ext
  intro p q
  refine Eq.trans ?_ (isProjMap_kirbyProj false p q).symm
  obtain ⟨(g : G), (y : G)⟩ := p
  obtain ⟨(g' : G), (y' : G)⟩ := q
  refine (congrArg (fun e => mat e _ _) ((forget (VecG k (1 : mulCocycles₃ G kˣ))).map_comp
    regObjectProj regObjectIncl)).trans ?_
  refine (mat_comp_apply _ _ _ _).trans ?_
  refine (Finset.sum_eq_single (g : G) ?_ ?_).trans ?_
  · intro (h : G) _ hh
    change (if (g, y) = (h, (1 : G)) then (1 : k) else 0) * _ = 0
    rw [if_neg fun e => hh (congrArg Prod.fst e).symm, zero_mul]
  · exact fun hn => absurd (Finset.mem_univ _) hn
  · change (if (g, y) = (g, (1 : G)) then (1 : k) else 0) *
      (if (g, (1 : G)) = (g', y') then (1 : k) else 0) = _
    rw [ite_zero_mul_ite_zero, one_mul]
    refine indicator_congr ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans h2, Or.inr (congrArg Prod.snd h1)⟩
    · rintro ⟨h1, h2 | h2⟩
      · simp at h2
      · change y = 1 at h2
        subst h2
        exact ⟨rfl, h1⟩

section Finrank

variable {K : Type u} [Field K]

/-- The morphisms out of the regular object are the vectors of the underlying space. -/
noncomputable def kirbyHomEquiv (Y : DrinfeldCenter (VecG K (1 : mulCocycles₃ G Kˣ))) :
    (kirbyObj K G ⟶ Y) ≃ₗ[K] (centerι Y → K) where
  toFun f i := mat ((forget (VecG K (1 : mulCocycles₃ G Kˣ))).map f)
    (show G × G from ((1 : G), centerDeg Y i)) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := kirbyHom Y v
  left_inv f := by
    classical
    apply DrinfeldCenter.hom_ext
    apply VecG.hom_ext
    rintro ⟨(g : G), (y : G)⟩ j
    refine Eq.trans ?_ (mat_hom_kirbyObj f g y j).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    split_ifs with hi
    · rw [hi]
      rfl
    · rw [mat_eq_zero ((forget (VecG K (1 : mulCocycles₃ G Kˣ))).map f)
        (i := ((1 : G), g * y * g⁻¹)) (j := i) (fun e => hi ?_), zero_mul]
      change (1 : G) * (g * y * g⁻¹) = centerDeg Y i at e
      rw [one_mul] at e
      exact e.symm
  right_inv v := by
    classical
    funext i
    change (∑ l, if centerDeg Y l = 1 * centerDeg Y i * 1⁻¹ then
      v l * centerLineMat Y 1 l i else 0) = v i
    rw [centerLineMat_one_cocycle, Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      split_ifs
      · rw [Matrix.one_apply_ne hl, mul_zero]
      · rfl
    · exact fun hn => absurd (Finset.mem_univ i) hn

/-- The morphisms from the regular object to `Y` have the dimension of `Y`. -/
theorem finrank_hom_kirbyObj (Y : DrinfeldCenter (VecG K (1 : mulCocycles₃ G Kˣ))) :
    Module.finrank K (kirbyObj K G ⟶ Y) = Fintype.card (centerι Y) := by
  rw [(kirbyHomEquiv Y).finrank_eq, Module.finrank_pi]

/-- The morphisms from the functions on `G` to an object of degree `1` have its dimension. -/
theorem finrank_hom_regObject {Y : DrinfeldCenter (VecG K (1 : mulCocycles₃ G Kˣ))}
    (hY : centerDegreeOne K (1 : mulCocycles₃ G Kˣ) Y) :
    Module.finrank K (regObject K G ⟶ Y) = Fintype.card (centerι Y) := by
  classical
  have hproj : ∀ f : kirbyObj K G ⟶ Y, kirbyProj K G false ≫ f = f := fun f => by
    apply DrinfeldCenter.hom_ext
    apply VecG.hom_ext
    rintro ⟨(g : G), (y : G)⟩ j
    rw [Functor.map_comp]
    refine (mat_comp_apply _ _ _ _).trans ((Finset.sum_eq_single ((g, y) : G × G) ?_ ?_).trans ?_)
    · intro q _ hq
      exact (congrArg (· * _) ((isProjMap_kirbyProj false (g, y) q).trans
        (if_neg fun e => hq e.1.symm))).trans (zero_mul _)
    · exact fun hn => absurd (Finset.mem_univ _) hn
    · refine (congrArg (· * _) (isProjMap_kirbyProj false (g, y) (g, y))).trans ?_
      by_cases hy : y = 1
      · exact (congrArg (· * _) (if_pos ⟨rfl, Or.inr hy⟩)).trans (one_mul _)
      · refine (congrArg (· * _) (if_neg ?_)).trans ((zero_mul _).trans ?_)
        · rintro ⟨-, h | h⟩
          · simp at h
          · exact hy h
        · refine (mat_eq_zero _ fun e => hy ?_).symm
          change (1 : G) * y = centerDeg Y j at e
          rwa [one_mul, hY j] at e
  refine Eq.trans ?_ (finrank_hom_kirbyObj Y)
  exact LinearEquiv.finrank_eq
    { toFun := fun f => regObjectProj ≫ f
      map_add' := fun f f' => Preadditive.comp_add _ _ _ _ f f'
      map_smul' := fun r f => Linear.comp_smul _ _ _ _ r f
      invFun := fun f => regObjectIncl ≫ f
      left_inv := fun f => by
        change regObjectIncl ≫ regObjectProj ≫ f = f
        rw [reassoc_of% regObjectIncl_comp_proj]
      right_inv := fun f => by
        change regObjectProj ≫ regObjectIncl ≫ f = f
        rw [reassoc_of% regObjectProj_comp_incl, hproj] }

end Finrank

end Dichromatic
