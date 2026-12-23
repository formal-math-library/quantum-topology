import Canon.Lemmas.FurtherTheory.OblomkovRozansky.GroupDerivative

/-!
# Maps equivariant for the diagonal of the Borel subgroup

The closure maps of Oblomkov and Rozansky, such as `(X, g, Y) ↦ (X, g, Y, g, Y)`, go from a space
with one copy of the Borel subgroup `B` to a space with two copies and carry the action of `B` to
that of the diagonal of `B²`.  Fields of operators pull back along such a map, their forms
restricted to the diagonal, and the pulled back total operator differs from the total operator by a
part in the strong group, with which homogeneous fields commute.

## Main definitions

* `FurtherTheory.DiagonalMorphism`: the maps.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory

variable {n : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)}

/-- A regular map from a space with one copy of the Borel subgroup `B` to a space with two copies,
equivariant along a homomorphism of the groups that is the diagonal `B → B²` and the identity of the
torus `T_sc`; its part in `G` is any regular homomorphism.  Closure maps are of this kind.

See more: standard notion (a map equivariant along a homomorphism of the acting groups, here the diagonal) -/
structure DiagonalMorphism (S' : BorelSpace G' R₀' n 1) (S : BorelSpace G R₀ n 2) where
  /-- The map of points. -/
  toFun : S'.Point → S.Point
  /-- The part in `G` of the map of groups. -/
  hom : EquivGroup G' n 1 →* G
  regular : ∀ a ∈ S.ring, (fun z => a (toFun z)) ∈ S'.ring
  regular_hom : ∀ a ∈ R₀, (fun h => a (hom h)) ∈ equivGroupRing R₀' n 1
  map_smul : ∀ (h : EquivGroup G' n 1) (z : S'.Point),
    toFun (h • z) = ((hom h, fun _ => h.2.1 0, h.2.2) : EquivGroup G n 2) • toFun z

/-- The total operator of a field is additive on cochains. -/
theorem totalOp_add {ℓ : ℕ} {S : BorelSpace G R₀ n ℓ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) {σ : W →ₗ[ℂ] W}
    {d : S.Field W W} {x y : Finset (Root n ℓ) → S.Point → W} (hx : x ∈ S.cochains W)
    (hy : y ∈ S.cochains W) :
    S.totalOp ρ σ d (x + y) = S.totalOp ρ σ d x + S.totalOp ρ σ d y := by
  simp only [totalOp, ce, ceOn_add hρ hx hy, act_add]
  abel

namespace DiagonalMorphism

variable {S' : BorelSpace G' R₀' n 1} {S : BorelSpace G R₀ n 2} (φ : DiagonalMorphism S' S)

/-- The map of groups: the diagonal on `B`, the identity on `T_sc`. -/
def groupHom : EquivGroup G' n 1 →* EquivGroup G n 2 where
  toFun h := (φ.hom h, fun _ => h.2.1 0, h.2.2)
  map_one' := Prod.ext (map_one φ.hom) rfl
  map_mul' g h := Prod.ext (map_mul φ.hom g h) rfl

/-- The part in `G` of a root subgroup of the diagonal. -/
abbrev groupCurve (a : Root n 1) (t : ℂ) : G :=
  φ.hom (rootSubgroup a t)

theorem groupHom_rootSubgroup (a : Root n 1) (t : ℂ) :
    φ.groupHom (rootSubgroup a t) = groupIncl (φ.groupCurve a t) *
      (rootSubgroup (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t) := by
  have hc : a.copy = 0 := Subsingleton.elim _ _
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · exact (mul_one _).symm.trans (congrArg _ (mul_one _).symm)
  · fin_cases k <;> simp [groupHom, rootSubgroup, hc]
  · simp [groupHom, rootSubgroup]

theorem comp_groupHom_mem {b : EquivGroup G n 2 → ℂ} (hb : b ∈ equivGroupRing R₀ n 2) :
    (fun h => b (φ.groupHom h)) ∈ equivGroupRing R₀' n 1 := by
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · exact φ.regular_hom c hc
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, p.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, p.2), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hy with rfl | rfl | rfl | rfl <;> simp [groupHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- A regular function on the group of the target is regular on the part in `G`. -/
theorem comp_groupIncl_mem {b : EquivGroup G n 2 → ℂ} (hb : b ∈ equivGroupRing R₀ n 2) :
    (fun h => b (groupIncl (φ.hom h))) ∈ equivGroupRing R₀' n 1 := by
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · exact φ.regular_hom c hc
    · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2)
    · exact Subalgebra.algebraMap_mem _ (((1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹)
    · rcases hy with rfl | rfl | rfl | rfl <;> simp [← Pi.one_def]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem isRegularCurve (a : Root n 1) : IsRegularCurve R₀ n (φ.groupCurve a) := fun _ hb => by
  simpa using comp_rootSubgroup_mem_polyRing a 1 (φ.comp_groupIncl_mem hb)

section Derivative

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n 2) W}

theorem isRationalRep_comp (hρ : IsRationalRep R₀ ρ) : IsRationalRep R₀' (ρ.comp φ.groupHom) :=
  fun w => comp_mem_regularMaps φ.groupHom (fun _ => φ.comp_groupHom_mem) (hρ w)

/-- A root of the diagonal differentiates a pulled back map by both copies of the root and by the
part in `G`. -/
theorem lie_comp (hρ : IsRationalRep R₀ ρ) (a : Root n 1) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    S'.lie (ρ.comp φ.groupHom) a (fun z => f (φ.toFun z)) = fun z =>
      (S.lie ρ (a.moveTo 0) f + S.lie ρ (a.moveTo 1) f +
        curveDeriv fun t => S.mapRep ρ (groupIncl (φ.groupCurve a t)) f) (φ.toFun z) := by
  let F : regularMaps S.ring W := ⟨f, hf⟩
  let R := regularMapsRep S ρ
  have hR : ∀ v, (fun h => R h v) ∈ regularMaps (equivGroupRing R₀ n 2) (regularMaps S.ring W) :=
    isRationalRep_regularMapsRep S hρ
  let L : regularMaps S.ring W →ₗ[ℂ] S'.Point → W :=
    (LinearMap.funLeft ℂ W φ.toFun).comp (regularMaps S.ring W).subtype
  have hroot : ∀ (b : Root n 2) v, (fun t => R (rootSubgroup b t) v) ∈
      regularMaps polyRing (regularMaps S.ring W) := fun b v =>
    comp_mem_regularMaps (fun t => rootSubgroup b t)
      (fun u hu => by simpa using comp_rootSubgroup_mem_polyRing b 1 hu) (hR v)
  have hcurve : ∀ v, (fun t => R (groupIncl (φ.groupCurve a t)) v) ∈
      regularMaps polyRing (regularMaps S.ring W) := fun v =>
    comp_mem_regularMaps (fun t => groupIncl (φ.groupCurve a t)) (φ.isRegularCurve a) (hR v)
  have h₀ : ∀ b : Root n 2, R (rootSubgroup b 0) = 1 := fun b => by
    rw [rootSubgroup_zero, map_one]
  have h₁ : R (groupIncl (φ.groupCurve a 0)) = 1 := by
    rw [groupCurve, rootSubgroup_zero, map_one]
    exact map_one R
  have hy := curve_apply_mem (hroot (a.moveTo 0)) (hroot (a.moveTo 1) F)
  have e : (fun t => S'.mapRep (ρ.comp φ.groupHom) (rootSubgroup a t) fun z => f (φ.toFun z)) =
      fun t => L (R (groupIncl (φ.groupCurve a t))
        (R (rootSubgroup (a.moveTo 0) t) (R (rootSubgroup (a.moveTo 1) t) F))) := by
    funext t z
    rw [mapRep_apply, φ.map_smul]
    show ρ (φ.groupHom (rootSubgroup a t))
      (f (φ.groupHom (rootSubgroup a t)⁻¹ • φ.toFun z)) = _
    rw [map_inv]
    show S.mapRep ρ (φ.groupHom (rootSubgroup a t)) f (φ.toFun z) = _
    rw [groupHom_rootSubgroup, map_mul, map_mul]
    rfl
  have hlie : ∀ b : Root n 2, (curveDeriv fun t => R (rootSubgroup b t) F).1 = S.lie ρ b f :=
    fun b => coe_curveDeriv_curve hρ b F
  have hG : (curveDeriv fun t => R (groupIncl (φ.groupCurve a t)) F).1 =
      curveDeriv fun t => S.mapRep ρ (groupIncl (φ.groupCurve a t)) f :=
    (curveDeriv_linearMap (regularMaps S.ring W).subtype (hcurve F)).symm
  rw [lie, e, curveDeriv_linearMap L (curve_apply_mem hcurve hy), curveDeriv_apply hcurve hy,
    curveDeriv_apply (hroot _) (hroot _ F), h₀, h₀, h₁]
  funext z
  rw [← hlie, ← hlie, ← hG, add_comm]
  rfl

variable {M : Finset (Root n 2) → S.Point → W}

/-- The part in `G` of the Chevalley–Eilenberg differential of a pulled back cochain. -/
def groupPart (ρ : Representation ℂ (EquivGroup G n 2) W) (M : Finset (Root n 2) → S.Point → W) :
    Finset (Root n 1) → S'.Point → W :=
  ∑ a, Forms.ext a (mergeForms φ.toFun (groupLie S ρ (φ.groupCurve a) M))

theorem mergeForms_mem (hM : M ∈ S.cochains W) : mergeForms φ.toFun M ∈ S'.cochains W :=
  mergeForms_mem_cochains φ.regular hM

/-- The differential of a pulled back cochain. -/
theorem ce_mergeForms (hρ : IsRationalRep R₀ ρ) (hM : M ∈ S.cochains W) :
    S'.ce (ρ.comp φ.groupHom) (mergeForms φ.toFun M) =
      mergeForms φ.toFun (S.ce ρ M) + φ.groupPart ρ M := by
  have hρ' := φ.isRationalRep_comp hρ
  refine cochains_ext_induction (P := fun M => S'.ce (ρ.comp φ.groupHom) (mergeForms φ.toFun M) =
    mergeForms φ.toFun (S.ce ρ M) + φ.groupPart ρ M) hM (fun x hx y hy ex ey => ?_)
    (fun f hf => ?_) fun b x hx ex => ?_
  · have hG : φ.groupPart ρ (x + y) = φ.groupPart ρ x + φ.groupPart ρ y := by
      simp only [groupPart, groupLie_add hρ (φ.isRegularCurve _) hx hy, map_add, Forms.ext_add,
        Finset.sum_add_distrib]
    simp only [ce] at ex ey ⊢
    rw [map_add, ceOn_add hρ' (φ.mergeForms_mem hx) (φ.mergeForms_mem hy), ceOn_add hρ hx hy,
      map_add, ex, ey, hG, add_add_add_comm]
  · have hsingle : ∀ u v : S'.Point → W, Forms.single (∅ : Finset (Root n 1)) (u + v) =
        Forms.single ∅ u + Forms.single ∅ v := fun u v => funext fun T => by
      by_cases hT : T = ∅ <;> simp [Forms.single, hT]
    have hcopy : ∀ k : Fin 2, ∑ b ∈ Finset.univ.filter (fun b : Root n 2 => b.copy = k),
        Forms.ext (b.moveTo 0) (Forms.single ∅ fun z => S.lie ρ b f (φ.toFun z)) =
          ∑ a : Root n 1, Forms.ext a
            (Forms.single ∅ fun z => S.lie ρ (a.moveTo k) f (φ.toFun z)) := fun k => by
      refine Finset.sum_bij' (fun b _ => b.moveTo 0) (fun a _ => a.moveTo k) (by simp) (by simp)
        (fun b hb => Root.ext' (Finset.mem_filter.1 hb).2.symm rfl rfl)
        (fun a _ => Root.ext' (Subsingleton.elim _ _) rfl rfl) fun b hb => ?_
      rw [show (b.moveTo (0 : Fin 1)).moveTo k = b from
        Root.ext' (Finset.mem_filter.1 hb).2.symm rfl rfl]
    have hsplit : ∑ b : Root n 2, Forms.ext (b.moveTo 0)
        (Forms.single ∅ fun z => S.lie ρ b f (φ.toFun z)) =
          (∑ a : Root n 1, Forms.ext a
            (Forms.single ∅ fun z => S.lie ρ (a.moveTo 0) f (φ.toFun z))) +
          ∑ a : Root n 1, Forms.ext a
            (Forms.single ∅ fun z => S.lie ρ (a.moveTo 1) f (φ.toFun z)) := by
      rw [← hcopy, ← hcopy, ← Finset.sum_filter_add_sum_filter_not _ fun b : Root n 2 => b.copy = 0]
      congr 2
      exact Finset.filter_congr fun b _ => by omega
    simp only [ce, groupPart]
    rw [mergeForms_single_empty, ceOn_single_empty, ceOn_single_empty,
      Finset.filter_true_of_mem fun (a : Root n 1) _ => Finset.mem_univ a.copy,
      Finset.filter_true_of_mem fun (a : Root n 2) _ => Finset.mem_univ a.copy, map_sum]
    simp only [mergeForms_ext, mergeForms_single_empty, groupLie_single hρ (φ.isRegularCurve _) hf]
    rw [hsplit, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [φ.lie_comp hρ a hf, ← Forms.ext_add, ← Forms.ext_add, ← hsingle, ← hsingle]
    rfl
  · have hG : φ.groupPart ρ (Forms.ext b x) = -Forms.ext (b.moveTo 0) (φ.groupPart ρ x) := by
      simp only [groupPart, ← groupLie_ext hρ (φ.isRegularCurve _) b hx, mergeForms_ext,
        Forms.ext_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => Forms.ext_ext _ _ _
    simp only [ce] at ex ⊢
    rw [hG, mergeForms_ext, ceOn_ext hρ b hx, ceOn_ext hρ' _ (φ.mergeForms_mem hx),
      if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), ex, map_sub, map_neg, map_sum,
      mergeForms_ext, Forms.ext_add, sub_add_eq_sub_sub,
      sub_eq_add_neg _ (Forms.ext _ (groupPart _ _ _))]
    simp only [mergeForms_ext]

/-- The representation through the part in `G` of the map of groups. -/
def groupRep (ρ : Representation ℂ (EquivGroup G n 2) W) :
    Representation ℂ (EquivGroup G' n 1) W :=
  ρ.comp ((MonoidHom.inl G _).comp φ.hom)

theorem isRationalRep_groupRep (hρ : IsRationalRep R₀ ρ) : IsRationalRep R₀' (φ.groupRep ρ) :=
  fun w => comp_mem_regularMaps (fun h => groupIncl (φ.hom h))
    (fun _ => φ.comp_groupIncl_mem) (hρ w)

/-- The derivative of a constant map in any space. -/
theorem curveDeriv_rep_const (hρ : IsRationalRep R₀ ρ) (a : Root n 1) (Z : Type) (w : W) :
    curveDeriv (fun t => fun _ : Z => ρ (groupIncl (φ.groupCurve a t)) w) =
      fun _ => curveDeriv fun t => ρ (groupIncl (φ.groupCurve a t)) w :=
  curveDeriv_linearMap (LinearMap.pi fun _ : Z => LinearMap.id)
    (comp_mem_regularMaps (fun t => groupIncl (φ.groupCurve a t)) (φ.isRegularCurve a) (hρ w))

theorem groupLie_const (hρ : IsRationalRep R₀ ρ) (a : Root n 1) (w : W) :
    groupLie S ρ (φ.groupCurve a) (Forms.single ∅ fun _ => w) =
      Forms.single ∅ fun _ => curveDeriv fun t => ρ (groupIncl (φ.groupCurve a t)) w := by
  rw [groupLie_single hρ (φ.isRegularCurve a) (const_mem_regularMaps w)]
  exact congrArg _ (φ.curveDeriv_rep_const hρ a S.Point w)

/-- On a constant the part in `G` is the differential of the representation through `G`. -/
theorem groupPart_const (hρ : IsRationalRep R₀ ρ) (w : W) :
    φ.groupPart ρ (Forms.single ∅ fun _ => w) =
      S'.ce (φ.groupRep ρ) (Forms.single ∅ fun _ => w) := by
  rw [ce, ceOn_single_empty, Finset.filter_true_of_mem fun a _ => Finset.mem_univ a.copy, groupPart]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [φ.groupLie_const hρ, mergeForms_single_empty]
  exact congrArg (fun f => Forms.ext a (Forms.single ∅ f))
    (φ.curveDeriv_rep_const hρ a S'.Point w).symm

end Derivative

section Total

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n 2) W} {ρ' : Representation ℂ (EquivGroup G n 2) W'}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

/-- A field of operators pulled back, its forms restricted to the diagonal. -/
abbrev pullField (f : S.Field W W') : S'.Field W W' :=
  mergeField φ.toFun f

theorem pullField_apply (f : S.Field W W') (T : Finset (Root n 1)) (z : S'.Point) (w : W) :
    φ.pullField f T z w =
      ∑ A ∈ T.powerset, Forms.shuffle A (T \ A) • f (splitRoots A T) (φ.toFun z) w := by
  simp [pullField, mergeField, mergeForms, LinearMap.sum_apply]

/-- The diagonal on the strong groups. -/
def strongHom (s : StrongGroup G' n 1) : StrongGroup G n 2 :=
  (φ.hom (strongIncl G' n 1 s), fun _ => s.2.1 0, s.2.2)

theorem groupHom_strongIncl (s : StrongGroup G' n 1) :
    φ.groupHom (strongIncl G' n 1 s) = strongIncl G n 2 (φ.strongHom s) :=
  rfl

theorem monomialWeight_strongHom {A T : Finset (Root n 1)} (h : A ⊆ T) (s : StrongGroup G' n 1) :
    monomialWeight G (splitRoots A T) (φ.strongHom s) = monomialWeight G' T s := by
  have hroot : ∀ (a : Root n 1) (k : Fin 2),
      rootWeight G (a.moveTo k : Root n 2) (φ.strongHom s) = rootWeight G' a s := fun a k => by
    have hc : a.copy = 0 := Subsingleton.elim _ _
    simp [rootWeight, strongHom, hc]
  rw [splitRoots, monomialWeight_union (disjoint_images _ _)]
  simp only [monomialWeight, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
    Finset.prod_image ((Root.moveTo_strictMono _).injective.injOn), hroot]
  rw [mul_comm]
  exact Finset.prod_sdiff h

/-- The pulled back field has the degree of the field. -/
theorem isHomogeneous_pullField {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S'.IsHomogeneous (ρ.comp φ.groupHom) σ (ρ'.comp φ.groupHom) σ' p (φ.pullField f) := by
  refine ⟨fun T w => ?_, fun T z w => ?_, fun s T z w => ?_⟩
  · have e : (fun z => φ.pullField f T z w) = ∑ A ∈ T.powerset,
        Forms.shuffle A (T \ A) • fun z => f (splitRoots A T) (φ.toFun z) w := by
      funext z
      rw [Finset.sum_apply]
      exact φ.pullField_apply f T z w
    rw [e]
    exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _
      (comp_mem_regularMaps φ.toFun φ.regular (hf.regular _ w))
  · simp only [pullField_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [_root_.map_smul, hf.parity, card_splitRoots (Finset.mem_powerset.1 hA), smul_comm]
  · simp only [pullField_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have e : φ.toFun (strongIncl G' n 1 s • z) = strongIncl G n 2 (φ.strongHom s) • φ.toFun z :=
      φ.map_smul _ z
    rw [e, _root_.map_smul, MonoidHom.comp_apply, MonoidHom.comp_apply, groupHom_strongIncl,
      hf.equivariant, φ.monomialWeight_strongHom (Finset.mem_powerset.1 hA), smul_comm]
    rfl

theorem act_mergeForms (f : S.Field W W') (M : Finset (Root n 2) → S.Point → W) :
    S'.act σ σ' (φ.pullField f) (mergeForms φ.toFun M) = mergeForms φ.toFun (S.act σ σ' f M) :=
  BorelSpace.act_mergeForms (S' := S') rfl f M

/-- The total operator of a pulled back cochain. -/
theorem totalOp_mergeForms (hρ : IsRationalRep R₀ ρ) (d : S.Field W W)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    S'.totalOp (ρ.comp φ.groupHom) σ (φ.pullField d) (mergeForms φ.toFun M) =
      mergeForms φ.toFun (S.totalOp ρ σ d M) + φ.groupPart ρ M := by
  rw [totalOp, totalOp, φ.ce_mergeForms hρ hM, act_mergeForms, map_add, add_right_comm]

/-- A homogeneous field commutes with the part in `G`, up to the sign of its degree. -/
theorem act_groupPart (hσ : ∀ w, σ (σ w) = w) {f : S.Field W W'}
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (hρ : IsRationalRep R₀ ρ)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    S'.act σ σ' (φ.pullField f) (φ.groupPart ρ M) =
      (-1 : ℂ) ^ p • φ.groupPart ρ' (S.act σ σ' f M) := by
  have hsum : ∀ x : Root n 1 → Finset (Root n 1) → S'.Point → W,
      S'.act σ σ' (φ.pullField f) (∑ a, x a) = ∑ a, S'.act σ σ' (φ.pullField f) (x a) := fun x =>
    map_sum (AddMonoidHom.mk' (S'.act σ σ' (φ.pullField f)) (act_add _)) x _
  rw [groupPart, hsum, groupPart, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [act_ext hσ (φ.isHomogeneous_pullField hf).parity, act_mergeForms,
    groupLie_act hσ hf hρ (φ.isRegularCurve a) hM]

theorem groupLie_totalOp (hσ : ∀ w, σ (σ w) = w) {d : S.Field W W}
    (hd : S.IsHomogeneous ρ σ ρ σ 1 d) (hρ : IsRationalRep R₀ ρ) (a : Root n 1)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    S.totalOp ρ σ d (groupLie S ρ (φ.groupCurve a) M) =
      groupLie S ρ (φ.groupCurve a) (S.totalOp ρ σ d M) := by
  have hc := φ.isRegularCurve a
  have hce : S.ce ρ M ∈ S.cochains W := ceOn_mem_cochains hρ hM
  rw [totalOp, totalOp, groupLie_ce hρ hc hM, groupLie_act hσ hd hρ hc hM,
    groupLie_add hρ hc hce (act_mem_cochains hd.regular hM)]

/-- The total operator anticommutes with the part in `G`, on constants. -/
theorem totalOp_groupPart (hσ : ∀ w, σ (σ w) = w) {d : S.Field W W}
    (hd : S.IsHomogeneous ρ σ ρ σ 1 d) (hρ : IsRationalRep R₀ ρ) (w : W) :
    S'.totalOp (ρ.comp φ.groupHom) σ (φ.pullField d)
        (φ.groupPart ρ (Forms.single ∅ fun _ => w)) =
      -φ.groupPart ρ (S.totalOp ρ σ d (Forms.single ∅ fun _ => w)) := by
  have hρ' := φ.isRationalRep_comp hρ
  have hG := φ.isRationalRep_groupRep hρ
  have hd' := φ.isHomogeneous_pullField hd
  have hconst : ∀ v : W, Forms.single ∅ (fun _ => v) ∈ S'.cochains W := const_mem_cochains
  have hext : ∀ (a : Root n 1) (v : W), S'.totalOp (ρ.comp φ.groupHom) σ (φ.pullField d)
      (Forms.ext a (Forms.single ∅ fun _ => v)) =
        S'.ce (φ.groupRep ρ) (Forms.ext a (Forms.single ∅ fun _ => v)) -
          Forms.ext a (mergeForms φ.toFun (S.totalOp ρ σ d (Forms.single ∅ fun _ => v))) := by
    intro a v
    have e := φ.totalOp_mergeForms (σ := σ) hρ d (const_mem_cochains (S := S) v)
    rw [mergeForms_single_empty, φ.groupPart_const hρ] at e
    rw [totalOp] at e ⊢
    rw [act_ext hσ hd'.parity, ce, ceOn_ext hρ' a (hconst v), ce, ceOn_ext hG a (hconst v)]
    rw [← sub_eq_iff_eq_add] at e
    rw [← e]
    simp only [ce, Forms.ext_sub, Forms.ext_add, zpow_one, neg_smul, one_smul]
    abel
  have hmem : ∀ a ∈ (Finset.univ : Finset (Root n 1)), Forms.ext a (Forms.single ∅ fun _ =>
      curveDeriv fun t => ρ (groupIncl (φ.groupCurve a t)) w) ∈ S'.cochains W := fun a _ =>
    ext_mem_cochains a (hconst _)
  have hpart : φ.groupPart ρ (Forms.single ∅ fun _ => w) = ∑ a, Forms.ext a
      (Forms.single ∅ fun _ => curveDeriv fun t => ρ (groupIncl (φ.groupCurve a t)) w) := by
    simp only [groupPart, φ.groupLie_const hρ, mergeForms_single_empty]
  have hsquare := ceOn_ceOn (K := Finset.univ) hG (hconst w)
  change S'.ce _ (S'.ce _ _) = 0 at hsquare
  rw [← φ.groupPart_const hρ, hpart, apply_sum_of_add (T := S'.ce (φ.groupRep ρ))
    (fun x hx y hy => ceOn_add hG hx hy) _ _ hmem] at hsquare
  rw [hpart, apply_sum_of_add (U := S'.cochains W)
    (T := S'.totalOp (ρ.comp φ.groupHom) σ (φ.pullField d))
    (fun x hx y hy => totalOp_add hρ' hx hy) _ _ hmem]
  simp only [hext, Finset.sum_sub_distrib]
  rw [hsquare, zero_sub, groupPart]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← φ.groupLie_totalOp hσ hd hρ a (const_mem_cochains w), φ.groupLie_const hρ]

end Total

end DiagonalMorphism

end FurtherTheory
