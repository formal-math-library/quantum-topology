import Canon.AlgebraicTopology.Spectrum.Symmetric.FunctionSpectrum

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v

namespace SSet.SymmetricSpectrum.FunctionSpectrumSanity

open Simplicial

/-- The one-point symmetric spectrum `∗`, every level the point. -/
def pt : SymmetricSpectrum.{u} where
  X _ := 𝟙_ SSet.{u}
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := toUnit_unique _ _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- A map out of `X ∧ Y` is determined by its restrictions along `i_{p,q}` (Schwede (5.2)).
Catalogue: ht-def-smash-product-of-symmetric-spectra. -/
theorem smash_hom_ext {X Y W : SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    {f g : smash X Y ⟶ W} (h : ∀ p q k hk, (smashι X Y).b p q k hk ≫ Hom.app f k =
      (smashι X Y).b p q k hk ≫ Hom.app g k) : f = g := by
  have key : ∀ f : smash X Y ⟶ W, Bimorphism.comp (smashBimorphism X Y) f =
      (bimorphisms X Y).corepresentableBy.homEquiv f :=
    fun f => ((bimorphisms X Y).corepresentableBy.homEquiv_eq f).symm
  apply ((bimorphisms X Y).corepresentableBy.homEquiv (Y := W)).injective
  rw [← key, ← key]
  have hb : ∀ b b' : Bimorphism X Y W, b.b = b'.b → b = b' := by
    rintro ⟨b, _, _, _, _, _⟩ ⟨b', _, _, _, _, _⟩ rfl
    rfl
  exact hb _ _ (funext fun p => funext fun q => funext fun k => funext fun hk => h p q k hk)

/-- An equation of maps of simplicial sets, read on a simplex. -/
theorem app_eq {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g) (k : SimplexCategoryᵒᵖ)
    (x : A.obj k) : f.app k x = g.app k x := by
  rw [h]

/-- The non-base vertex of `S⁰`. -/
abbrev s0 (k : SimplexCategoryᵒᵖ) : (sphereSpectrum.{u}.X 0).obj k :=
  some ⟨Fin.elim0, fun i => i.elim0⟩

/-- Every vertex of `S⁰` off the basepoint is `s0`. -/
theorem eq_s0 {k : SimplexCategoryᵒᵖ} (v : OpenCube.{u} 0 k) :
    (some v : (sphereSpectrum.{u}.X 0).obj k) = s0 k :=
  congrArg some (Subtype.ext (funext fun i => i.elim0))

/-- `χ_{p,0} = 1`. -/
theorem blockShuffle_zero_right (p : ℕ) : Equiv.Perm.blockShuffle p 0 = 1 := by
  ext i
  simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    Equiv.Perm.one_apply]
  obtain ⟨i, hi⟩ := i
  rw [finAddFlip_apply_mk_left (show i < p from hi)]
  exact Nat.zero_add i

/-- `χ_{0,p} = 1`, transported. -/
theorem blockShuffleTo_zero_left (p k : ℕ) (h : 0 + p = k) :
    Equiv.Perm.blockShuffleTo 0 p k h = 1 := by
  subst h
  ext i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, Equiv.Perm.blockShuffle,
    Equiv.trans_apply, finCongr_apply, finCongr_symm, Fin.val_cast, Equiv.Perm.one_apply]
  obtain ⟨i, hi⟩ := i
  rw [Fin.cast_mk, finAddFlip_apply_mk_right (Nat.zero_le i)]
  exact Nat.sub_zero i

/-- A spectrum all of whose identities factor through the basepoint is a zero object
for bimorphisms: every bimorphism out of it is the base map. -/
theorem bim_eq_base_of_zero {P Z W : SymmetricSpectrum.{u}}
    (hP : ∀ n, 𝟙 (P.X n) = toUnit _ ≫ P.base n) (c : Bimorphism P Z W) (n r k : ℕ)
    (h : n + r = k) : c.b n r k h = toUnit _ ≫ W.base k := by
  have e : c.b n r k h = ((toUnit _ ≫ P.base n) ▷ Z.X r) ≫ c.b n r k h := by
    rw [← hP, id_whiskerRight, Category.id_comp]
  rw [e, comp_whiskerRight, Category.assoc, c.base_left, ← Category.assoc, comp_toUnit]

/-- A bimorphism out of `∗` is the base map. -/
theorem bim_pt_left {Y W : SymmetricSpectrum.{u}} (c : Bimorphism pt.{u} Y W) (n r k : ℕ)
    (h : n + r = k) : c.b n r k h = toUnit _ ≫ W.base k :=
  bim_eq_base_of_zero (fun _ => toUnit_unique _ _) c n r k h

/-- Maps out of a smash product whose bimorphisms are all base maps agree. -/
theorem smash_hom_ext_of_base {X Y W : SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    (hb : ∀ (c : Bimorphism X Y W) n r k h, c.b n r k h = toUnit _ ≫ W.base k)
    (f g : smash X Y ⟶ W) : f = g :=
  smash_hom_ext fun p q k hk => (hb ((smashι X Y).comp f) p q k hk).trans
    (hb ((smashι X Y).comp g) p q k hk).symm

/-- `∗ ∧ Y` is a zero object: its identity factors through the basepoint. -/
theorem pt_smash_zero {Y : SymmetricSpectrum.{u}} [(bimorphisms pt.{u} Y).IsCorepresentable]
    (n : ℕ) : 𝟙 ((smash pt.{u} Y).X n) = toUnit _ ≫ (smash pt.{u} Y).base n := by
  let P := smash pt.{u} Y
  let e : P ⟶ P :=
    { app n := toUnit _ ≫ P.base n
      base n := by rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _),
        Category.id_comp]
      act n γ := by rw [← Category.assoc, comp_toUnit, Category.assoc, P.act_base]
      σ n := by rw [← Category.assoc, comp_toUnit, comp_whiskerRight, Category.assoc, P.σ_base,
        ← Category.assoc, comp_toUnit] }
  have he : e = 𝟙 P :=
    smash_hom_ext_of_base (fun c n r k h => bim_pt_left c n r k h) e (𝟙 P)
  exact (congrArg (fun f => Hom.app f n) he).symm

/-- The inverse of `α` carries `x ∧ (y ∧ z)` back to `(x ∧ y) ∧ z`.
Catalogue: ht-con-associativity-isomorphism-symmetric-monoidal-structure. -/
theorem SmashAssociator.comm_inv {X Y Z : SymmetricSpectrum.{u}}
    [(bimorphisms X Y).IsCorepresentable] [(bimorphisms (smash X Y) Z).IsCorepresentable]
    [(bimorphisms Y Z).IsCorepresentable] [(bimorphisms X (smash Y Z)).IsCorepresentable]
    (a : SmashAssociator X Y Z) (p q r : ℕ) :
    (X.X p ◁ (smashι Y Z).b q r (q + r) rfl) ≫ (smashι X (smash Y Z)).b p (q + r) (p + q + r)
      (Nat.add_assoc p q r).symm ≫ Hom.app a.iso.inv (p + q + r) =
    (α_ (X.X p) (Y.X q) (Z.X r)).inv ≫ ((smashι X Y).b p q (p + q) rfl ▷ Z.X r) ≫
      (smashι (smash X Y) Z).b (p + q) r (p + q + r) rfl := by
  have hi : Hom.app a.iso.hom (p + q + r) ≫ Hom.app a.iso.inv (p + q + r) = 𝟙 _ :=
    congrArg (fun f => Hom.app f (p + q + r)) a.iso.hom_inv_id
  rw [← Category.assoc, ← a.comm p q r]
  simp only [Category.assoc, hi, Category.comp_id]

/-- Degenerate case `X = ∗`: `∗ ∧ Y` is a zero object, so `(∗ ∧ Y) ∧ Z` has exactly one map to
every spectrum and any two associators `α_{∗,Y,Z}` have the same underlying isomorphism.
Catalogue: ht-con-associativity-isomorphism-symmetric-monoidal-structure. -/
theorem SmashAssociator.iso_eq_of_pt {Y Z : SymmetricSpectrum.{u}}
    [(bimorphisms pt.{u} Y).IsCorepresentable] [(bimorphisms (smash pt.{u} Y) Z).IsCorepresentable]
    [(bimorphisms Y Z).IsCorepresentable] [(bimorphisms pt.{u} (smash Y Z)).IsCorepresentable]
    (a b : SmashAssociator pt.{u} Y Z) : a.iso = b.iso :=
  Iso.ext (smash_hom_ext_of_base (fun c n r k h => bim_eq_base_of_zero pt_smash_zero c n r k h)
    a.iso.hom b.iso.hom)

/-- On a non-base simplex of `Sⁿ`, `σ` appends an interior coordinate. -/
theorem sphere_σ_some {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : OpenCube.{u} n k)
    (t : (Δ[1] : SSet.{u}).obj k) (ht : CubeInterior k t) :
    (sphereSpectrum.{u}.σ n).app k (some x, t) =
      some ⟨Fin.snoc (α := fun _ => _) x.1 t, Fin.lastCases (by rw [Fin.snoc_last]; exact ht)
        (fun j => by rw [Fin.snoc_castSucc]; exact x.2 j)⟩ := by
  change OpenCube.normalize (Fin.snoc (α := fun _ => _) x.1 t) = _
  rw [OpenCube.normalize, dif_pos]

/-- On a non-base simplex of `Sⁿ`, `γ ∈ Σₙ` permutes the coordinates. -/
theorem sphere_act_some {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (x : OpenCube.{u} n k) :
    (sphereSpectrum.{u}.act n γ).hom.app k (some x) =
      some ⟨fun i => x.1 (γ.symm i), fun _ => x.2 _⟩ := by
  change OpenCube.normalize (fun i => x.1 (γ.symm i)) = _
  rw [OpenCube.normalize, dif_pos]

/-- Test in bidegree `(1, 1, 1)`: at `S, S, S` the trimorphism composite followed by `α`, the left
unitor of `S ∧ S` and the right unitor of `S` is the concatenation `S¹ ∧ S¹ ∧ S¹ → S³` (`μ` twice):
`((v ∧ w) ∧ z) ↦ (v, w, z)`. Uses `comm`, the unit laws and `χ_{2,1} · (w, z, v) = (v, w, z)`.
Catalogue: ht-con-associativity-isomorphism-symmetric-monoidal-structure. -/
theorem SmashAssociator.test_one_one_one
    [(bimorphisms sphereSpectrum.{u} sphereSpectrum.{u}).IsCorepresentable]
    [(bimorphisms (smash sphereSpectrum.{u} sphereSpectrum.{u})
      sphereSpectrum.{u}).IsCorepresentable]
    [(bimorphisms sphereSpectrum.{u}
      (smash sphereSpectrum.{u} sphereSpectrum.{u})).IsCorepresentable]
    (a : SmashAssociator sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u})
    (l : SmashLeftUnitor (smash sphereSpectrum.{u} sphereSpectrum.{u}))
    (ρ : SmashRightUnitor sphereSpectrum.{u}) (k : SimplexCategoryᵒᵖ)
    (v w z : OpenCube.{u} 1 k) :
    (Hom.app ρ.iso.hom 3).app k ((Hom.app l.iso.hom 3).app k ((Hom.app a.iso.hom 3).app k
      (((smashι (smash sphereSpectrum.{u} sphereSpectrum.{u}) sphereSpectrum.{u}).b 2 1 3
        rfl).app k ⟨((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b 1 1 2 rfl).app k
          ⟨some v, some w⟩, some z⟩))) =
    (SSet.sphereLevelμ 2 1 3 rfl).app k ⟨(SSet.sphereLevelμ 1 1 2 rfl).app k ⟨some v, some w⟩,
      some z⟩ := by
  let S := sphereSpectrum.{u}
  let x := ((smashι S S).b 1 1 2 rfl).app k ⟨some w, some z⟩
  have h1 : (Hom.app a.iso.hom 3).app k (((smashι (smash S S) S).b 2 1 3 rfl).app k
      ⟨((smashι S S).b 1 1 2 rfl).app k ⟨some v, some w⟩, some z⟩) =
      ((smashι S (smash S S)).b 1 2 3 (Nat.add_comm 1 2)).app k ⟨some v, x⟩ :=
    app_eq (a.comm 1 1 1) k ⟨some v, some w, some z⟩
  have h2 : (Hom.app l.iso.hom 3).app k (((smashι S (smash S S)).b 1 2 3
      (Nat.add_comm 1 2)).app k ⟨some v, x⟩) =
      ((smash S S).act 3 (Equiv.Perm.blockShuffle 2 1)).hom.app k
        (((smash S S).σ 2).app k ⟨x, v.1 0⟩) :=
    l.comm 2 1 k x v
  have h3 : ((smash S S).σ 2).app k ⟨x, v.1 0⟩ =
      ((smashι S S).b 1 2 3 rfl).app k ⟨some w, (S.σ 1).app k ⟨some z, v.1 0⟩⟩ :=
    (app_eq ((smashι S S).σ_right 1 1) k ⟨some w, some z, v.1 0⟩).symm
  have h4 : ∀ y, (Hom.app ρ.iso.hom 3).app k (((smash S S).act 3
      (Equiv.Perm.blockShuffle 2 1)).hom.app k y) =
      (S.act 3 (Equiv.Perm.blockShuffle 2 1)).hom.app k ((Hom.app ρ.iso.hom 3).app k y) :=
    fun y => app_eq (Hom.act ρ.iso.hom 3 _) k y
  rw [h1, h2, h4, h3, sphere_σ_some z (v.1 0) (v.2 0)]
  have h5 := ρ.comm 1 2 k (some w) ⟨Fin.snoc (α := fun _ => _) z.1 (v.1 0),
    Fin.lastCases (by rw [Fin.snoc_last]; exact v.2 0)
      (fun j => by rw [Fin.snoc_castSucc]; exact z.2 j)⟩
  refine (congrArg _ h5).trans ?_
  change (S.act 3 (Equiv.Perm.blockShuffle 2 1)).hom.app k ((S.σ 2).app k
    ((S.σ 1).app k (some w, z.1 0), v.1 0)) = _
  rw [sphere_σ_some w (z.1 0) (z.2 0), sphere_σ_some _ (v.1 0) (v.2 0), sphere_act_some]
  refine congrArg some (Subtype.ext (funext fun i => ?_))
  fin_cases i <;> rfl

/-- Degenerate bidegree `(0, 0, 0)`: at `S, S, S` the trimorphism composite followed by `α` and the
two unitors sends the non-base vertex `(1 ∧ 1) ∧ 1` to the non-base vertex of `S⁰` (from `comm`).
Catalogue: ht-con-associativity-isomorphism-symmetric-monoidal-structure. -/
theorem SmashAssociator.test_zero_zero_zero
    [(bimorphisms sphereSpectrum.{u} sphereSpectrum.{u}).IsCorepresentable]
    [(bimorphisms (smash sphereSpectrum.{u} sphereSpectrum.{u})
      sphereSpectrum.{u}).IsCorepresentable]
    [(bimorphisms sphereSpectrum.{u}
      (smash sphereSpectrum.{u} sphereSpectrum.{u})).IsCorepresentable]
    (a : SmashAssociator sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u})
    (l : SmashLeftUnitor (smash sphereSpectrum.{u} sphereSpectrum.{u}))
    (ρ : SmashRightUnitor sphereSpectrum.{u}) (k : SimplexCategoryᵒᵖ) :
    (Hom.app ρ.iso.hom 0).app k ((Hom.app l.iso.hom 0).app k ((Hom.app a.iso.hom 0).app k
      (((smashι (smash sphereSpectrum.{u} sphereSpectrum.{u}) sphereSpectrum.{u}).b 0 0 0
        rfl).app k ⟨((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b 0 0 0 rfl).app k
          ⟨s0 k, s0 k⟩, s0 k⟩))) = s0 k := by
  let S := sphereSpectrum.{u}
  let x := ((smashι S S).b 0 0 0 rfl).app k ⟨s0 k, s0 k⟩
  have h1 : (Hom.app a.iso.hom 0).app k (((smashι (smash S S) S).b 0 0 0 rfl).app k
      ⟨((smashι S S).b 0 0 0 rfl).app k ⟨s0 k, s0 k⟩, s0 k⟩) =
      ((smashι S (smash S S)).b 0 0 0 rfl).app k ⟨s0 k, x⟩ :=
    app_eq (a.comm 0 0 0) k ⟨s0 k, s0 k, s0 k⟩
  have h2 := l.comm 0 0 k x ⟨Fin.elim0, fun i => i.elim0⟩
  rw [blockShuffle_zero_right, map_one] at h2
  have h2' : (Hom.app l.iso.hom 0).app k (((smashι S (smash S S)).b 0 0 0 rfl).app k
      ⟨s0 k, x⟩) = x := h2
  have h3 : (Hom.app ρ.iso.hom 0).app k x = s0 k :=
    ρ.comm 0 0 k (s0 k) ⟨Fin.elim0, fun i => i.elim0⟩
  rw [h1, h2', h3]

/-- `τ_{Y,X} ∘ τ_{X,Y} = Id_{X ∧ Y}`.
Catalogue: ht-con-symmetry-isomorphism-braiding-for-the-smash-product. -/
theorem smashBraiding_hom_comp {X Y : SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    [(bimorphisms Y X).IsCorepresentable] (τ : SmashBraiding X Y) (τ' : SmashBraiding Y X) :
    τ.hom ≫ τ'.hom = 𝟙 _ := by
  have hv : ∀ n m (i : Fin (n + m)), (Equiv.Perm.blockShuffle n m i : ℕ) =
      if (i : ℕ) < n then i + m else i - n := by
    rintro n m ⟨i, hi⟩
    simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    split_ifs with h
    · rw [finAddFlip_apply_mk_left h]
      exact Nat.add_comm _ _
    · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
  have hχ : ∀ p q k (h1 : q + p = k) (h2 : p + q = k),
      Equiv.Perm.blockShuffleTo q p k h1 * Equiv.Perm.blockShuffleTo p q k h2 = 1 := by
    intro p q k h1 h2
    subst h2
    ext i
    have := i.isLt
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.blockShuffleTo,
      Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast, hv]
    split_ifs <;> omega
  have hact : ∀ (Z : SymmetricSpectrum.{u}) (n : ℕ) (a b : Equiv.Perm (Fin n)),
      (Z.act n a).hom ≫ (Z.act n b).hom = (Z.act n (b * a)).hom := by
    intro Z n a b
    rw [map_mul]
    rfl
  have hsw : ∀ A B : SSet.{u}, lift (snd A B) (fst A B) ≫ lift (snd B A) (fst B A) = 𝟙 _ :=
    fun A B => by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]
  refine smash_hom_ext fun p q k hk => ?_
  change (smashι X Y).b p q k hk ≫ Hom.app τ.hom k ≫ Hom.app τ'.hom k =
    (smashι X Y).b p q k hk ≫ 𝟙 _
  rw [← Category.assoc, τ.comm, smashTwistComponent, Category.assoc, Category.assoc,
    Hom.act τ'.hom, reassoc_of% (τ'.comm q p k), smashTwistComponent]
  simp only [Category.assoc]
  rw [reassoc_of% (hsw _ _), hact, hχ, map_one]
  rfl

/-- The twist in bidegree `(2, 1)` reshuffles by `χ_{1,2} = (0 2 1)`, the inverse of `finRotate 3`
(not by `χ_{2,1}`, nor trivially).
Catalogue: ht-con-symmetry-isomorphism-braiding-for-the-smash-product. -/
theorem smashTwistComponent_two_one (X Y : SymmetricSpectrum.{u})
    [(bimorphisms Y X).IsCorepresentable] : smashTwistComponent X Y 2 1 3 rfl =
      lift (snd _ _) (fst _ _) ≫ (smashι Y X).b 1 2 3 rfl ≫
        ((smash Y X).act 3 (finRotate 3).symm).hom := by
  have key : Equiv.Perm.blockShuffleTo 1 2 3 rfl = (finRotate 3).symm := by
    decide
  unfold smashTwistComponent
  rw [key]

/-- Degenerate bidegree `q = 0`: the `(p, 0)`-component of the twist is the swap followed by
`i_{0,p}`, with no reshuffle (`χ_{0,p} = 1`).
Catalogue: ht-con-symmetry-isomorphism-braiding-for-the-smash-product. -/
theorem smashTwistComponent_zero_right (X Y : SymmetricSpectrum.{u})
    [(bimorphisms Y X).IsCorepresentable] (p : ℕ) :
    smashTwistComponent X Y p 0 p (Nat.add_zero p) =
      lift (snd (X.X p) (Y.X 0)) (fst _ _) ≫ (smashι Y X).b 0 p p (Nat.zero_add p) := by
  unfold smashTwistComponent
  rw [blockShuffleTo_zero_left, map_one]
  change _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- Right unit convention in bidegree `(2, 1)`: `i_{2,1}(x, t) ↦ σ₂(x, t)`, with no reshuffle.
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash. -/
theorem SmashRightUnitor.comm_two_one {X : SymmetricSpectrum.{u}}
    [(bimorphisms X sphereSpectrum.{u}).IsCorepresentable] (ρ : SmashRightUnitor X)
    (k : SimplexCategoryᵒᵖ) (x : (X.X 2).obj k) (v : OpenCube.{u} 1 k) :
    (Hom.app ρ.iso.hom 3).app k (((smashι X sphereSpectrum.{u}).b 2 1 3 rfl).app k ⟨x, some v⟩) =
      (X.σ 2).app k ⟨x, v.1 0⟩ := by
  exact ρ.comm 2 1 k x v

/-- Left unit convention in bidegree `(2, 1)`: `i_{1,2}(t, x) ↦ χ_{2,1} · σ₂(x, t)` with
`χ_{2,1} = finRotate 3` (not `χ_{1,2}`, nor trivial).
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash. -/
theorem SmashLeftUnitor.comm_two_one {X : SymmetricSpectrum.{u}}
    [(bimorphisms sphereSpectrum.{u} X).IsCorepresentable] (l : SmashLeftUnitor X)
    (k : SimplexCategoryᵒᵖ) (x : (X.X 2).obj k) (v : OpenCube.{u} 1 k) :
    (Hom.app l.iso.hom 3).app k (((smashι sphereSpectrum.{u} X).b 1 2 3 rfl).app k ⟨some v, x⟩) =
      (X.act 3 (finRotate 3)).hom.app k ((X.σ 2).app k ⟨x, v.1 0⟩) := by
  have key : Equiv.Perm.blockShuffle 2 1 = finRotate 3 := by
    decide
  have h := l.comm 2 1 k x v
  rw [key] at h
  exact h

/-- Right unit convention in bidegree `(p, 0)`: `i_{p,0}(x, s) ↦ x` for `s` the non-base vertex
of `S⁰` (`σ⁰ = id`).
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash. -/
theorem SmashRightUnitor.comm_zero {X : SymmetricSpectrum.{u}}
    [(bimorphisms X sphereSpectrum.{u}).IsCorepresentable] (ρ : SmashRightUnitor X) (p : ℕ)
    (k : SimplexCategoryᵒᵖ) (x : (X.X p).obj k) (v : OpenCube.{u} 0 k) :
    (Hom.app ρ.iso.hom p).app k (((smashι X sphereSpectrum.{u}).b p 0 p rfl).app k ⟨x, some v⟩) =
      x :=
  ρ.comm p 0 k x v

/-- Left unit convention in bidegree `(0, p)`: `i_{0,p}(s, x) ↦ x` for `s` the non-base vertex
of `S⁰` (`σ⁰ = id`, `χ_{p,0} = 1`).
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash. -/
theorem SmashLeftUnitor.comm_zero {X : SymmetricSpectrum.{u}}
    [(bimorphisms sphereSpectrum.{u} X).IsCorepresentable] (l : SmashLeftUnitor X) (p : ℕ)
    (k : SimplexCategoryᵒᵖ) (x : (X.X p).obj k) (v : OpenCube.{u} 0 k) :
    (Hom.app l.iso.hom p).app k (((smashι sphereSpectrum.{u} X).b 0 p p (Nat.zero_add p)).app k
      ⟨some v, x⟩) = x := by
  have h := l.comm p 0 k x v
  rw [blockShuffle_zero_right, map_one] at h
  exact h

/-- On `S ∧ S` the left and right unit conventions agree in bidegree `(1, 1)`: both send
`i_{1,1}(v, w)` to the concatenation `(v, w) ∈ S²`.
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash. -/
theorem unitors_agree_sphere [(bimorphisms sphereSpectrum.{u} sphereSpectrum.{u}).IsCorepresentable]
    (l : SmashLeftUnitor sphereSpectrum.{u}) (ρ : SmashRightUnitor sphereSpectrum.{u})
    (k : SimplexCategoryᵒᵖ) (v w : OpenCube.{u} 1 k) :
    (Hom.app l.iso.hom (1 + 1)).app k (((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b 1 1 (1 + 1)
      (Nat.add_comm 1 1)).app k ⟨some v, some w⟩) =
    (Hom.app ρ.iso.hom (1 + 1)).app k (((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b 1 1 (1 + 1)
      rfl).app k ⟨some v, some w⟩) := by
  rw [l.comm 1 1 k (some w) v, ρ.comm 1 1 k (some v) w]
  have hs : Equiv.Perm.blockShuffle 1 1 = Equiv.swap 0 1 := by
    decide
  have hw : ∀ i, CubeInterior k (Fin.snoc (α := fun _ => _) w.1 (v.1 (Fin.last 0)) i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact v.2 _
    · rw [Fin.snoc_castSucc]; exact w.2 j
  have hv : ∀ i, CubeInterior k (Fin.snoc (α := fun _ => _) v.1 (w.1 (Fin.last 0)) i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact w.2 _
    · rw [Fin.snoc_castSucc]; exact v.2 j
  have hf : (fun i => Fin.snoc (α := fun _ => _) w.1 (v.1 (Fin.last 0))
      ((Equiv.swap (0 : Fin 2) 1).symm i)) = Fin.snoc (α := fun _ => _) v.1 (w.1 (Fin.last 0)) := by
    funext i
    fin_cases i <;> rfl
  rw [hs]
  change OpenCube.lift (fun a i => a ((Equiv.swap (0 : Fin 2) 1).symm i))
      (OpenCube.normalize (Fin.snoc (α := fun _ => _) w.1 (v.1 (Fin.last 0)))) =
    OpenCube.normalize (Fin.snoc (α := fun _ => _) v.1 (w.1 (Fin.last 0)))
  rw [OpenCube.normalize, dif_pos hw]
  change OpenCube.normalize (fun i => Fin.snoc (α := fun _ => _) w.1 (v.1 (Fin.last 0))
      ((Equiv.swap (0 : Fin 2) 1).symm i)) = _
  rw [hf, OpenCube.normalize, dif_pos hv]

/-- For `n = 2` the transposition acts by `t₀ = τ_{X,X}`, an involution.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem tensorPowSwap_two_comp_self {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) :
    rightTensorPowSwap X 2 0 (by omega) ≫ rightTensorPowSwap X 2 0 (by omega) =
      𝟙 (rightTensorPow X 2) := by
  exact SymmetricCategory.symmetry X X

/-- In a cartesian monoidal category `t₀` on `X^(3) = X × (X × X)` swaps the first two factors: the
first output coordinate is the second input coordinate.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem tensorPowSwap_three_fst {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] (X : C) :
    rightTensorPowSwap X 3 0 (by omega) ≫ fst X (X ⊗ X) = snd X (X ⊗ X) ≫ fst X X := by
  change ((α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom) ≫ fst _ _ = _
  simp only [Category.assoc, associator_hom_fst, whiskerRight_fst_assoc, braiding_hom_fst,
    associator_inv_fst_snd]

/-- The `Σ₂`-action on `X^(2)` is unique: it is pinned down by `t₀`.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem TensorPowPermAction.act_eq_two {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] {X : C} (a b : TensorPowPermAction X 2) : a.act = b.act := by
  have hγ : ∀ γ : Equiv.Perm (Fin 2), γ = 1 ∨ γ = Equiv.swap 0 1 := by
    intro γ
    have h10 : γ 1 ≠ γ 0 := γ.injective.ne (by decide)
    have hcase : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
    rcases hcase (γ 0) with h0 | h0 <;> rcases hcase (γ 1) with h1 | h1
    · exact absurd (h1.trans h0.symm) h10
    · exact Or.inl (Equiv.ext fun i => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h0, h1, Equiv.Perm.coe_one, id_eq])
    · exact Or.inr (Equiv.ext fun i => by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h0, h1,
          Equiv.swap_apply_left, Equiv.swap_apply_right])
    · exact absurd (h1.trans h0.symm) h10
  refine MonoidHom.ext fun γ => ?_
  rcases hγ γ with rfl | rfl
  · rw [map_one, map_one]
  · exact Iso.ext ((a.act_swap 0 (by omega)).trans (b.act_swap 0 (by omega)).symm)

/-- Degenerate cases `n ≤ 1`: `Σ₀` and `Σ₁` are trivial, so `TensorPowPermAction X n` exists (the
trivial action; there is no adjacent transposition) and is unique.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem TensorPowPermAction.exists_unique_of_le_one {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] (X : C) (n : ℕ) (hn : n ≤ 1) :
    Nonempty (TensorPowPermAction X n) ∧ ∀ a b : TensorPowPermAction X n, a.act = b.act := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  refine ⟨⟨⟨1, fun i h => absurd h (by omega)⟩⟩, fun a b => MonoidHom.ext fun γ => ?_⟩
  rw [Subsingleton.elim γ 1, map_one, map_one]

/-- The braid relation `t₀ t₁ t₀ = t₁ t₀ t₁` on `X^(3)` (Remark 5.12, from the hexagons): the
Yang–Baxter equation.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem tensorPowSwap_three_braid {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) :
    rightTensorPowSwap X 3 0 (by omega) ≫ rightTensorPowSwap X 3 1 (by omega) ≫
      rightTensorPowSwap X 3 0 (by omega) =
    rightTensorPowSwap X 3 1 (by omega) ≫ rightTensorPowSwap X 3 0 (by omega) ≫
      rightTensorPowSwap X 3 1 (by omega) := by
  change ((α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom) ≫ (X ◁ (β_ X X).hom) ≫
      ((α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom) =
    (X ◁ (β_ X X).hom) ≫ ((α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom) ≫
      (X ◁ (β_ X X).hom)
  simpa only [Category.assoc] using BraidedCategory.yang_baxter X X X

/-- The evaluation corresponds to the identity: `lift ev = Id`.
Catalogue: ht-def-function-spectrum-2. -/
theorem FunctionSpectrum.lift_ev {X Y : SymmetricSpectrum.{u}} (F : FunctionSpectrum X Y) :
    F.lift F.ev = 𝟙 F.obj :=
  (F.uniq F.ev (𝟙 _) fun p q k h => by
    change (𝟙 _ ▷ X.X q) ≫ _ = _
    rw [id_whiskerRight, Category.id_comp]).symm

/-- `Hom_S(X, Y)` is unique up to isomorphism.
Catalogue: ht-def-function-spectrum-2. -/
theorem FunctionSpectrum.nonempty_iso {X Y : SymmetricSpectrum.{u}} (F G : FunctionSpectrum X Y) :
    Nonempty (F.obj ≅ G.obj) := by
  have key : ∀ F G : FunctionSpectrum X Y, G.lift F.ev ≫ F.lift G.ev = 𝟙 F.obj := by
    intro F G
    refine (F.uniq F.ev _ fun p q k h => ?_).trans (FunctionSpectrum.lift_ev F)
    change ((Hom.app (G.lift F.ev) p ≫ Hom.app (F.lift G.ev) p) ▷ X.X q) ≫ _ = _
    rw [comp_whiskerRight, Category.assoc, F.fac, G.fac]
  exact ⟨⟨G.lift F.ev, F.lift G.ev, key F G, key G F⟩⟩

/-- Degenerate case: `Hom_S(X, ∗)` is terminal, every spectrum has exactly one map to it.
Catalogue: ht-def-function-spectrum-2. -/
theorem FunctionSpectrum.subsingleton_hom_pt {X : SymmetricSpectrum.{u}}
    (F : FunctionSpectrum X pt.{u}) (Z : SymmetricSpectrum.{u}) : Subsingleton (Z ⟶ F.obj) := by
  let b : Bimorphism Z X pt.{u} :=
    { b := fun _ _ _ _ => toUnit _
      base_left := fun _ _ _ _ => toUnit_unique _ _
      base_right := fun _ _ _ _ => toUnit_unique _ _
      equivariant := fun _ _ _ _ _ _ => toUnit_unique _ _
      σ_right := fun _ _ => toUnit_unique _ _
      σ_left := fun _ _ => toUnit_unique _ _ }
  exact ⟨fun f g => (F.uniq b f fun _ _ _ _ => toUnit_unique _ _).trans
    (F.uniq b g fun _ _ _ _ => toUnit_unique _ _).symm⟩

/-- Every non-base simplex of `S^{q+1}` is `σ(s, t)`. -/
theorem sphere_σ_init (q : ℕ) (k : SimplexCategoryᵒᵖ) (v : OpenCube.{u} (q + 1) k) :
    (sphereSpectrum.{u}.σ q).app k
      (some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩, v.1 (Fin.last q)) = some v := by
  change OpenCube.normalize (Fin.snoc (α := fun _ => _) (Fin.init v.1) (v.1 (Fin.last q))) = _
  rw [Fin.snoc_init_self, OpenCube.normalize, dif_pos v.2]

/-- A bimorphism `b : (W, S) → Y` is `σ^q` of its `(p, 0)`-component at the vertex. -/
theorem bim_sphere_right {W Y : SymmetricSpectrum.{u}} (b : Bimorphism W sphereSpectrum.{u} Y)
    (p : ℕ) (k : SimplexCategoryᵒᵖ) (x : (W.X p).obj k) : ∀ (q : ℕ) (v : OpenCube.{u} q k),
    (b.b p q (p + q) rfl).app k ⟨x, some v⟩ =
      iterStructureMap Y.σ p k q ((b.b p 0 p rfl).app k ⟨x, s0 k⟩) v.1 := by
  intro q
  induction q with
  | zero => intro v; rw [eq_s0 v]; rfl
  | succ q ih =>
    intro v
    rw [← sphere_σ_init q k v]
    refine (app_eq (b.σ_right p q) k
      (x, (some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩, v.1 (Fin.last q)))).trans ?_
    change (Y.σ (p + q)).app k ((b.b p q (p + q) rfl).app k
      ⟨x, some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩⟩, v.1 (Fin.last q)) = _
    rw [ih]
    rfl

/-- The map `W → Y`, `x ↦ b_{p,0}(x, 1)`, of a bimorphism `b : (W, S) → Y`. -/
noncomputable def sphereLift {W Y : SymmetricSpectrum.{u}}
    (b : Bimorphism W sphereSpectrum.{u} Y) : W ⟶ Y where
  app p := lift (𝟙 _) (toUnit _ ≫ SSet.sphereLevelι₀) ≫ b.b p 0 p rfl
  base p := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
    app_eq (b.base_left p 0 p rfl) k (a, s0 k))
  act p γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    have e := app_eq (b.equivariant p 0 p rfl γ 1) k (x, s0 k)
    have hperm : (finCongr (rfl : p + 0 = p)).permCongr (Equiv.Perm.blockSum p 0 (γ, 1)) = γ := by
      ext i
      obtain ⟨i, hi⟩ := i
      exact congrArg Fin.val (show Equiv.Perm.blockSum p 0 (γ, 1) (Fin.castAdd 0 (⟨i, hi⟩ : Fin p))
        = Fin.castAdd 0 (γ ⟨i, hi⟩) by
          simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
            MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
            Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
            finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
            finSumFinEquiv_apply_left])
    rw [hperm] at e
    exact e)
  σ p := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    have e := app_eq (b.σ_left p 0) k ((x, s0 k), t)
    have hperm : Equiv.Perm.blockSum p (0 + 1)
        (1, Equiv.Perm.blockShuffleTo 1 0 (0 + 1) (Nat.add_comm 1 0)) = 1 := by
      rw [show Equiv.Perm.blockShuffleTo 1 0 (0 + 1) (Nat.add_comm 1 0) = 1 from
        Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _]
      exact map_one _
    rw [hperm, map_one] at e
    exact e.symm)

/-- `Hom_S(S, Y) = Y`, with evaluation a unit bimorphism `u : (Y, S) → Y`. -/
noncomputable def functionSpectrumSphere {Y : SymmetricSpectrum.{u}}
    (u : Bimorphism Y sphereSpectrum.{u} Y)
    (hu : ∀ p q k (x : (Y.X p).obj k) (v : OpenCube.{u} q k),
      (u.b p q (p + q) rfl).app k ⟨x, some v⟩ = iterStructureMap Y.σ p k q x v.1) :
    FunctionSpectrum sphereSpectrum.{u} Y where
  obj := Y
  ev := u
  lift b := sphereLift b
  fac b p q k h := by
    subst h
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => ?_)
    cases s with
    | none =>
      exact (app_eq (u.base_right p q _ rfl) j (_, ⟨⟩)).trans
        (app_eq (b.base_right p q _ rfl) j (x, ⟨⟩)).symm
    | some v => exact (hu p q j _ v).trans (bim_sphere_right b p j x q v).symm
  uniq b f hf := by
    refine Hom.ext (funext fun p => NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun x => ?_))
    exact (hu p 0 k _ ⟨Fin.elim0, fun i => i.elim0⟩).symm.trans (app_eq (hf p 0 p rfl) k (x, s0 k))

/-- `Hom_S(S, Y) ≅ Y`, for `Y` with a unit bimorphism `u : (Y, S) → Y` whose
`(p, q)`-component is `σ^q` (the right unit of `Y`; `functionSpectrumSphere u` is `Y` itself).
Catalogue: ht-def-function-spectrum-2. -/
theorem FunctionSpectrum.nonempty_iso_sphere {Y : SymmetricSpectrum.{u}}
    (u : Bimorphism Y sphereSpectrum.{u} Y)
    (hu : ∀ p q k (x : (Y.X p).obj k) (v : OpenCube.{u} q k),
      (u.b p q (p + q) rfl).app k ⟨x, some v⟩ = iterStructureMap Y.σ p k q x v.1)
    (F : FunctionSpectrum sphereSpectrum.{u} Y) : Nonempty (F.obj ≅ Y) :=
  FunctionSpectrum.nonempty_iso F (functionSpectrumSphere u hu)

/-- Degenerate case: `Map(X ∧ FₙS⁰, ∗)` has a single simplex in each degree.
Catalogue: ht-con-explicit-description-of-the-function-spectrum-via-mapping-sp. -/
theorem functionSpectrumLevel_pt [toSymmetricSequence.{u}.IsRightAdjoint]
    (X : SymmetricSpectrum.{u}) (n : ℕ)
    [(bimorphisms X ((free n).obj ((ev 0).obj sphereSpectrum.{u}))).IsCorepresentable]
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((functionSpectrumLevel X pt.{u} n).right.obj k) :=
  ⟨fun _ _ => HalfSmashHom.ext (funext fun _ => toUnit_unique _ _)⟩

/-- The vertex of `Δ[0]`. -/
noncomputable def vertex0 : 𝟙_ SSet.{u} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- Vertices of `Map(A, Y)` are maps `A ⟶ Y`. -/
noncomputable def mappingSpaceVertexEquiv (A Y : SymmetricSpectrum.{u}) :
    (mappingSpace A Y).right.obj (Opposite.op ⦋0⦌) ≃ (A ⟶ Y) where
  toFun H :=
    { app n := lift (𝟙 _) (toUnit _ ≫ vertex0) ≫ H.app n
      base n := by
        have e : A.base n ≫ lift (𝟙 _) (toUnit _ ≫ vertex0) =
            lift (𝟙 _) (toUnit _ ≫ vertex0) ≫ (A.base n ▷ Δ[0]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, lift_fst, Category.comp_id, whiskerRight_fst,
              lift_fst_assoc, Category.id_comp]
          · simp only [Category.assoc, lift_snd, whiskerRight_snd, comp_toUnit_assoc]
        rw [reassoc_of% e, H.base, ← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _),
          Category.id_comp]
      act n γ := by
        have e : (A.act n γ).hom ≫ lift (𝟙 _) (toUnit _ ≫ vertex0) =
            lift (𝟙 _) (toUnit _ ≫ vertex0) ≫ ((A.act n γ).hom ▷ Δ[0]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, lift_fst, Category.comp_id, whiskerRight_fst,
              lift_fst_assoc, Category.id_comp]
          · simp only [Category.assoc, lift_snd, whiskerRight_snd, comp_toUnit_assoc]
        rw [reassoc_of% e, H.act, Category.assoc]
      σ n := by
        have e : A.σ n ≫ lift (𝟙 _) (toUnit _ ≫ vertex0) =
            (lift (𝟙 _) (toUnit _ ≫ vertex0) ▷ Δ[1]) ≫ lift (lift (fst _ _ ≫ fst _ _)
              (snd _ _)) (fst _ _ ≫ snd _ _) ≫ (A.σ n ▷ Δ[0]) := by
          apply CartesianMonoidalCategory.hom_ext
          · have e3 : (lift (𝟙 (A.X n)) (toUnit _ ≫ vertex0) ▷ Δ[1]) ≫
                lift (fst _ _ ≫ fst _ _) (snd _ _) = 𝟙 _ :=
              CartesianMonoidalCategory.hom_ext _ _
                (by simp only [comp_lift, whiskerRight_fst_assoc, lift_fst, Category.comp_id,
                  whiskerRight_snd, lift_fst_snd, Category.id_comp])
                (by simp only [comp_lift, whiskerRight_fst_assoc, lift_fst, Category.comp_id,
                  whiskerRight_snd, lift_fst_snd, Category.id_comp])
            simp only [comp_lift, Category.comp_id, comp_toUnit_assoc, lift_fst,
              lift_whiskerRight, whiskerRight_fst_assoc, lift_snd]
            rw [reassoc_of% e3]
          · exact stdSimplex.ext₀
        change A.σ n ≫ lift (𝟙 _) (toUnit _ ≫ vertex0) ≫ H.app (n + 1) =
          ((lift (𝟙 _) (toUnit _ ≫ vertex0) ≫ H.app n) ▷ Δ[1]) ≫ Y.σ n
        rw [reassoc_of% e, comp_whiskerRight, Category.assoc, H.σ] }
  invFun f :=
    { app n := fst _ _ ≫ f.app n
      base n := by
        rw [whiskerRight_fst_assoc, f.base]
        exact congrArg (· ≫ Y.base n) (toUnit_unique _ _)
      act n γ := by rw [whiskerRight_fst_assoc, f.act, Category.assoc]
      σ n := by
        have e2 : fst (A.X n) Δ[0] ▷ Δ[1] = lift (fst _ _ ≫ fst _ _) (snd _ _) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp only [whiskerRight_fst, lift_fst])
            (by simp only [whiskerRight_snd, lift_snd])
        rw [comp_whiskerRight, Category.assoc, ← f.σ, whiskerRight_fst_assoc, lift_fst_assoc,
          e2] }
  left_inv H := by
    refine HalfSmashHom.ext (funext fun n => ?_)
    change (fst _ _ ≫ lift (𝟙 _) (toUnit _ ≫ vertex0)) ≫ H.app n = H.app n
    have e : fst (A.X n) Δ[0] ≫ lift (𝟙 _) (toUnit _ ≫ vertex0) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp only [Category.assoc, lift_fst,
        Category.comp_id, Category.id_comp]) (stdSimplex.ext₀)
    rw [e, Category.id_comp]
  right_inv f := by
    refine Hom.ext (funext fun n => ?_)
    change lift (𝟙 _) (toUnit _ ≫ vertex0) ≫ fst _ _ ≫ f.app n = f.app n
    rw [lift_fst_assoc, Category.id_comp]

/-- The vertices of the explicit level `Map(X ∧ FₙS⁰, Y)` are the maps `X ∧ FₙS⁰ ⟶ Y`: the source
object is `X ∧ FₙS⁰` (HSS Remark 2.2.12).
Catalogue: ht-con-explicit-description-of-the-function-spectrum-via-mapping-sp. -/
theorem functionSpectrumLevel_vertexEquiv [toSymmetricSequence.{u}.IsRightAdjoint]
    (X Y : SymmetricSpectrum.{u}) (n : ℕ)
    [(bimorphisms X ((free n).obj ((ev 0).obj sphereSpectrum.{u}))).IsCorepresentable] :
    Nonempty ((functionSpectrumLevel X Y n).right.obj (Opposite.op ⦋0⦌) ≃
      (smash X ((free n).obj ((ev 0).obj sphereSpectrum.{u})) ⟶ Y)) :=
  ⟨mappingSpaceVertexEquiv _ _⟩

/-- Pointed maps `S⁰ → Yₙ` are the maps from the point to `Yₙ` (the image of the
non-base vertex). -/
noncomputable def sphereZeroHomEquiv (Y : SymmetricSpectrum.{u}) (n : ℕ) :
    ((ev 0).obj sphereSpectrum.{u} ⟶ (ev n).obj Y) ≃ (𝟙_ SSet.{u} ⟶ Y.X n) where
  toFun f := SSet.sphereLevelι₀ ≫ f.right
  invFun φ := Under.homMk
    { app k := TypeCat.ofHom fun x => x.elim ((Y.base n).app k PUnit.unit)
        fun _ => φ.app k PUnit.unit
      naturality k k' θ := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        cases x with
        | none =>
          change (Y.base n).app k' PUnit.unit = (Y.X n).map θ ((Y.base n).app k PUnit.unit)
          exact NatTrans.naturality_apply (Y.base n) θ PUnit.unit
        | some v =>
          have hs : (sphereSpectrum.{u}.X 0).map θ (some v) = s0 k' := eq_s0 _
          change Option.elim ((sphereSpectrum.{u}.X 0).map θ (some v))
            ((Y.base n).app k' PUnit.unit) (fun _ => φ.app k' PUnit.unit) =
              (Y.X n).map θ (φ.app k PUnit.unit)
          rw [hs]
          exact NatTrans.naturality_apply φ θ PUnit.unit }
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
  left_inv f := by
    refine Under.UnderMorphism.ext (NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun x => ?_))
    cases x with
    | none => exact (app_eq (Under.w f) k PUnit.unit).symm
    | some v =>
      change f.right.app k (s0 k) = f.right.app k (some v)
      rw [eq_s0 v]
  right_inv _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- `Fₙ ⊣ Evₙ`, composed from `Gₙ ⊣ Evₙ` (symmetric sequences) and `S ⊗ (−) ⊣ U`. -/
noncomputable def freeEvAdjunction [toSymmetricSequence.{u}.IsRightAdjoint] (n : ℕ) :
    free.{u} n ⊣ toSymmetricSequence ⋙ SymmetricSequence.eval PointedSSet.{u} n :=
  (evaluationAdjunctionRight PointedSSet.{u} (⟨n⟩ : PermutationCategory)).comp
    (Adjunction.ofIsRightAdjoint toSymmetricSequence)

/-- On vertices (HSS Proposition 2.2.6): the vertices of `Map(FₙS⁰, Y)` are the vertices of
`Yₙ`, through `Map(A, Y)₀ = Sp^Σ(A, Y)`, `Fₙ ⊣ Evₙ` and `S∗(S⁰, Yₙ) = (Yₙ)₀`.
Catalogue: ht-con-explicit-description-of-the-function-spectrum-via-mapping-sp. -/
theorem mappingSpace_free_vertexEquiv [toSymmetricSequence.{u}.IsRightAdjoint]
    (Y : SymmetricSpectrum.{u}) (n : ℕ) :
    Nonempty ((mappingSpace ((free n).obj ((ev 0).obj sphereSpectrum.{u})) Y).right.obj
      (Opposite.op ⦋0⦌) ≃ (Y.X n).obj (Opposite.op ⦋0⦌)) :=
  ⟨(mappingSpaceVertexEquiv _ Y).trans (((freeEvAdjunction n).homEquiv _ Y).trans
    ((sphereZeroHomEquiv Y n).trans (SSet.unitHomEquiv _)))⟩

/-- At `X = S`, on vertices: given the left unit convention of `FₙS⁰`, the vertices of the
defined level `functionSpectrumLevel S Y n = Map(S ∧ FₙS⁰, Y)` are the vertices of `Yₙ`
(`Hom_S(S, Y)ₙ = Yₙ`), through `Map(A, Y)₀ = Sp^Σ(A, Y)`, `S ∧ FₙS⁰ ≅ FₙS⁰` and
`Map(FₙS⁰, Y)₀ = (Yₙ)₀`.
Catalogue: ht-con-explicit-description-of-the-function-spectrum-via-mapping-sp. -/
theorem functionSpectrumLevel_sphere_vertexEquiv [toSymmetricSequence.{u}.IsRightAdjoint]
    (Y : SymmetricSpectrum.{u}) (n : ℕ)
    [(bimorphisms sphereSpectrum.{u}
      ((free n).obj ((ev 0).obj sphereSpectrum.{u}))).IsCorepresentable]
    (l : SmashLeftUnitor ((free n).obj ((ev 0).obj sphereSpectrum.{u}))) :
    Nonempty ((functionSpectrumLevel sphereSpectrum.{u} Y n).right.obj (Opposite.op ⦋0⦌) ≃
      (Y.X n).obj (Opposite.op ⦋0⦌)) :=
  ⟨(mappingSpaceVertexEquiv _ Y).trans ((l.iso.homCongr (Iso.refl Y)).trans
    ((mappingSpaceVertexEquiv _ Y).symm.trans (mappingSpace_free_vertexEquiv Y n).some))⟩

/-- `ξ^{0,1}` in bidegree `(1, 0)` reshuffles `(X ∧ Y)₂` by `χ_{1,1}`, the transposition.
Catalogue: ht-con-interchange-morphism-between-shift-and-smash-product. -/
theorem shiftSmashInterchange_swap (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] :
    shiftSmashInterchange X Y 0 1 1 0 1 1 2 rfl rfl rfl =
      (smashι X Y).b 1 1 2 rfl ≫ ((smash X Y).act 2 (Equiv.swap 0 1)).hom := by
  have key : (finCongr (by omega : 0 + (1 + 1 + 0) = 2)).permCongr (Equiv.Perm.blockSum 0
      (1 + 1 + 0) (1, Equiv.Perm.blockSum (1 + 1) 0 (Equiv.Perm.blockShuffle 1 1, 1))) =
        Equiv.swap 0 1 := by
    decide
  unfold shiftSmashInterchange
  rw [key]

/-- `ξ^{0,1}` in bidegree `(2, 0)` reshuffles `(X ∧ Y)₃` by `χ_{2,1} = finRotate 3` (not `χ_{1,2}`).
Catalogue: ht-con-interchange-morphism-between-shift-and-smash-product. -/
theorem shiftSmashInterchange_rotate (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] :
    shiftSmashInterchange X Y 0 1 2 0 2 1 3 rfl rfl rfl =
      (smashι X Y).b 2 1 3 rfl ≫ ((smash X Y).act 3 (finRotate 3)).hom := by
  have key : (finCongr (by omega : 0 + (2 + 1 + 0) = 3)).permCongr (Equiv.Perm.blockSum 0
      (2 + 1 + 0) (1, Equiv.Perm.blockSum (2 + 1) 0 (Equiv.Perm.blockShuffle 2 1, 1))) =
        finRotate 3 := by
    decide
  unfold shiftSmashInterchange
  rw [key]

/-- `ξ^{0,0}` is the identity of `X ∧ Y` on components: `1_0 + χ_{p,0} + 1_q = 1`.
Catalogue: ht-con-interchange-morphism-between-shift-and-smash-product. -/
theorem shiftSmashInterchange_zero_zero (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] (p q : ℕ) :
    shiftSmashInterchange X Y 0 0 p q p q (p + q) (Nat.zero_add p) (Nat.zero_add q) rfl =
      (smashι X Y).b p q (p + q) rfl := by
  have key : (finCongr (by omega : 0 + (p + 0 + q) = p + q)).permCongr (Equiv.Perm.blockSum 0
      (p + 0 + q) (1, Equiv.Perm.blockSum (p + 0) q (Equiv.Perm.blockShuffle p 0, 1))) = 1 := by
    rw [blockShuffle_zero_right, show ((1 : Equiv.Perm (Fin (p + 0))), (1 : Equiv.Perm (Fin q)))
      = 1 from rfl, map_one, show ((1 : Equiv.Perm (Fin 0)), (1 : Equiv.Perm (Fin (p + 0 + q))))
      = 1 from rfl, map_one]
    ext i
    simp only [Equiv.permCongr_apply, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  unfold shiftSmashInterchange
  rw [key, map_one]
  exact Category.comp_id _

/-- `ξ^{1,1}` in bidegree `(1, 1)` reshuffles `(X ∧ Y)₄` by `1_1 + χ_{1,1} + 1_1 = (1 2)`: both
identity blocks are exercised.
Catalogue: ht-con-interchange-morphism-between-shift-and-smash-product. -/
theorem shiftSmashInterchange_one_one (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] :
    shiftSmashInterchange X Y 1 1 1 1 2 2 4 rfl rfl rfl =
      (smashι X Y).b 2 2 4 rfl ≫ ((smash X Y).act 4 (Equiv.swap 1 2)).hom := by
  have key : (finCongr (by omega : 1 + (1 + 1 + 1) = 4)).permCongr (Equiv.Perm.blockSum 1
      (1 + 1 + 1) (1, Equiv.Perm.blockSum (1 + 1) 1 (Equiv.Perm.blockShuffle 1 1, 1))) =
        Equiv.swap 1 2 := by
    decide
  unfold shiftSmashInterchange
  rw [key]

/-- The square (5.17) commutes in bidegree `(0, 0)`, by the bilinearity (5.1) of `i`.
Catalogue: ht-con-the-commuting-square-expressing-the-shift-of-a-smash-product. -/
theorem shiftSmashSquare_zero (X Y : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable] :
    shiftSmashSquareLeft X Y 0 0 = shiftSmashSquareRight X Y 0 0 := by
  have e1 : ∀ (Z : SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n)), n = 1 →
      (Z.act n γ).hom = 𝟙 _ := by
    rintro Z n γ rfl
    rw [Subsingleton.elim γ 1, map_one]
    rfl
  have hL : lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫
      (X.X 0 ◁ lift (snd _ _) (fst _ _)) ≫ (α_ (X.X 0) Δ[1] (Y.X 0)).inv =
        𝟙 ((X.X 0 ⊗ Δ[1]) ⊗ Y.X 0) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp only [lift_whiskerLeft_assoc, comp_lift, lift_snd, lift_fst, lift_lift_associator_inv,
        lift_comp_fst_snd, lift_fst_snd, Category.id_comp]
    · simp only [lift_whiskerLeft_assoc, comp_lift, lift_snd, lift_fst, lift_lift_associator_inv,
      lift_comp_fst_snd, lift_fst_snd, Category.id_comp]
  unfold shiftSmashSquareLeft shiftSmashSquareRight shiftSmashInterchange
  simp only [e1, Category.comp_id]
  rw [← lift_whiskerLeft (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) (Y.σ 0),
    Category.assoc, (smashι X Y).σ_right 0 0, (smashι X Y).σ_left 0 0]
  simp only [e1, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hL]

/-- In the square (5.17), `λ_X` on level `2` reshuffles `σ₂(x, t) ∈ X₃` by `χ_{2,1} = finRotate 3`.
Catalogue: ht-con-the-commuting-square-expressing-the-shift-of-a-smash-product. -/
theorem shiftSmashSquareLeft_two_zero (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] :
    shiftSmashSquareLeft X Y 2 0 = ((X.σ 2 ≫ (X.act (2 + 1) (finRotate 3)).hom) ▷ Y.X 0) ≫
      shiftSmashInterchange X Y 1 0 2 0 (2 + 1) 0 (2 + 0 + 1) (by omega) (by omega) (by omega) := by
  have key : Equiv.Perm.blockShuffle 2 1 = finRotate 3 := by decide
  unfold shiftSmashSquareLeft
  rw [key]

/-- In the square (5.17), `λ_Y` on level `2` reshuffles `σ₂(y, t) ∈ Y₃` by `χ_{2,1} = finRotate 3`.
Catalogue: ht-con-the-commuting-square-expressing-the-shift-of-a-smash-product. -/
theorem shiftSmashSquareRight_zero_two (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] :
    shiftSmashSquareRight X Y 0 2 = lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫
      Y.σ 2 ≫ (Y.act (2 + 1) (finRotate 3)).hom) ≫
        shiftSmashInterchange X Y 0 1 0 2 0 (2 + 1) (0 + 2 + 1) (by omega) (by omega)
          (by omega) := by
  have key : Equiv.Perm.blockShuffle 2 1 = finRotate 3 := by decide
  unfold shiftSmashSquareRight
  rw [key]

/-- `χ_{n,m}(i) = i + m` for `i < n`, `χ_{n,m}(i) = i - n` otherwise. -/
theorem blockShuffle_val (n m : ℕ) (i : Fin (n + m)) :
    (Equiv.Perm.blockShuffle n m i : ℕ) = if (i : ℕ) < n then i + m else i - n := by
  obtain ⟨i, hi⟩ := i
  simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Nat.add_comm _ _
  · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]

/-- `(γ + τ)(i) = γ(i)` for `i < n`, `(γ + τ)(i) = n + τ(i - n)` otherwise. -/
theorem blockSum_val (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (i : Fin (n + m)) : (Equiv.Perm.blockSum n m (γ, τ) i : ℕ) =
      if h : (i : ℕ) < n then (γ ⟨i, h⟩ : ℕ) else n + (τ ⟨i - n, by omega⟩ : ℕ) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, a.isLt, dif_pos]
  · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [dif_neg (by omega)]
    congr 3
    ext
    simp only [Nat.add_sub_cancel_left]

/-- `Σₙ` acts on the left, `(b · (a · −)) = (b * a) · −`. -/
theorem act_comp_act (Z : SymmetricSpectrum.{u}) (n : ℕ) (a b : Equiv.Perm (Fin n)) :
    (Z.act n a).hom ≫ (Z.act n b).hom = (Z.act n (b * a)).hom := by
  rw [map_mul]
  rfl

/-- The identity permutation acts trivially. -/
theorem act_one_hom (Z : SymmetricSpectrum.{u}) (n : ℕ) : (Z.act n 1).hom = 𝟙 _ := by
  rw [map_one]
  rfl

/-- The left-bottom path of (5.17) is `λ_{X∧Y}` on components, for all `p, q`:
`((x, t), y) ↦ χ_{p+q,1} · σ(i_{p,q}(x, y), t)`, from `(χ_{p,1} + 1_q) = χ_{p+q,1}(1_p + χ_{1,q})`.
Catalogue: ht-con-the-commuting-square-expressing-the-shift-of-a-smash-product. -/
theorem shiftSmashSquareLeft_eq (X Y : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable]
    (p q : ℕ) : shiftSmashSquareLeft X Y p q =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ (smashι X Y).b p q (p + q) rfl)
          (fst _ _ ≫ snd _ _) ≫ (smash X Y).σ (p + q) ≫
        ((smash X Y).act (p + q + 1) (Equiv.Perm.blockShuffle (p + q) 1)).hom := by
  have hP1 : (finCongr (by omega : 1 + (p + 0 + q) = p + q + 1)).permCongr
      (Equiv.Perm.blockSum 1 (p + 0 + q)
        (1, Equiv.Perm.blockSum (p + 0) q (Equiv.Perm.blockShuffle p 0, 1))) = 1 := by
    rw [blockShuffle_zero_right, show ((1 : Equiv.Perm (Fin (p + 0))), (1 : Equiv.Perm (Fin q)))
      = 1 from rfl, map_one, show ((1 : Equiv.Perm (Fin 1)), (1 : Equiv.Perm (Fin (p + 0 + q))))
      = 1 from rfl, map_one]
    ext i
    simp only [Equiv.permCongr_apply, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  have hE : (finCongr (by omega : p + 1 + q = p + q + 1)).permCongr (Equiv.Perm.blockSum (p + 1) q
      (Equiv.Perm.blockShuffle p 1, 1)) =
    Equiv.Perm.blockShuffle (p + q) 1 * Equiv.Perm.blockSum p (q + 1)
      (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) := by
    ext i
    have := i.isLt
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
      Fin.val_cast, blockSum_val, blockShuffle_val, Equiv.Perm.blockShuffleTo,
      Equiv.Perm.one_apply]
    split_ifs <;> simp_all <;> omega
  have hT : lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫
      (α_ (X.X p) (Y.X q) Δ[1]).hom ≫ (X.X p ◁ lift (snd _ _) (fst _ _)) ≫
        (α_ (X.X p) Δ[1] (Y.X q)).inv = 𝟙 ((X.X p ⊗ Δ[1]) ⊗ Y.X q) := by
    simp only [lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc, comp_lift, lift_snd,
      lift_fst, lift_lift_associator_inv, lift_comp_fst_snd, lift_fst_snd]
  have heq := (smashι X Y).equivariant (p + 1) q (p + q + 1) (by omega)
    (Equiv.Perm.blockShuffle p 1) 1
  rw [act_one_hom, tensorHom_id] at heq
  unfold shiftSmashSquareLeft shiftSmashInterchange
  rw [hP1, act_one_hom, Category.comp_id, comp_whiskerRight, Category.assoc, heq,
    ← lift_whiskerRight, Category.assoc, reassoc_of% ((smashι X Y).σ_left p q)]
  rw [reassoc_of% hT, act_comp_act, hE]

/-- The top-right path of (5.17) is `λ_{X∧Y}` on components as well, for all `p, q`:
`(1_0 + (χ_{p,1} + 1_q)) (1_p + χ_{q,1}) = χ_{p+q,1}`.
Catalogue: ht-con-the-commuting-square-expressing-the-shift-of-a-smash-product. -/
theorem shiftSmashSquareRight_eq (X Y : SymmetricSpectrum.{u})
    [(bimorphisms X Y).IsCorepresentable] (p q : ℕ) : shiftSmashSquareRight X Y p q =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ (smashι X Y).b p q (p + q) rfl)
          (fst _ _ ≫ snd _ _) ≫ (smash X Y).σ (p + q) ≫
        ((smash X Y).act (p + q + 1) (Equiv.Perm.blockShuffle (p + q) 1)).hom := by
  have hP : (finCongr (by omega : 0 + (p + 1 + q) = p + q + 1)).permCongr
      (Equiv.Perm.blockSum 0 (p + 1 + q)
        (1, Equiv.Perm.blockSum (p + 1) q (Equiv.Perm.blockShuffle p 1, 1))) *
      (finCongr (by omega : p + (q + 1) = p + q + 1)).permCongr (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffle q 1)) = Equiv.Perm.blockShuffle (p + q) 1 := by
    ext i
    have := i.isLt
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
      Fin.val_cast, blockSum_val, blockShuffle_val, Equiv.Perm.one_apply]
    split_ifs <;> simp_all <;> omega
  have hT : lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫
      (α_ (X.X p) (Y.X q) Δ[1]).inv =
        lift (lift (fst (X.X p ⊗ Δ[1]) (Y.X q) ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) := by
    rw [lift_lift_associator_inv]
  have heq := (smashι X Y).equivariant p (q + 1) (p + q + 1) (by omega) 1
    (Equiv.Perm.blockShuffle q 1)
  rw [act_one_hom, id_tensorHom] at heq
  have hl : lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ Y.σ q ≫
      (Y.act (q + 1) (Equiv.Perm.blockShuffle q 1)).hom) =
      lift (fst (X.X p ⊗ Δ[1]) (Y.X q) ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫
        (X.X p ◁ Y.σ q) ≫ (X.X p ◁ (Y.act (q + 1) (Equiv.Perm.blockShuffle q 1)).hom) := by
    rw [lift_whiskerLeft_assoc, lift_whiskerLeft, Category.assoc]
  unfold shiftSmashSquareRight shiftSmashInterchange
  rw [hl, Category.assoc, Category.assoc, reassoc_of% heq,
    reassoc_of% ((smashι X Y).σ_right p q), reassoc_of% hT, act_comp_act, hP,
    lift_whiskerRight_assoc]

/-- The square (5.17) commutes on components in every bidegree `(p, q)`.
Catalogue: ht-con-the-commuting-square-expressing-the-shift-of-a-smash-product. -/
theorem shiftSmashSquare_comm (X Y : SymmetricSpectrum.{u}) [(bimorphisms X Y).IsCorepresentable]
    (p q : ℕ) : shiftSmashSquareLeft X Y p q = shiftSmashSquareRight X Y p q :=
  (shiftSmashSquareLeft_eq X Y p q).trans (shiftSmashSquareRight_eq X Y p q).symm

end SSet.SymmetricSpectrum.FunctionSpectrumSanity

namespace SSet.SymmetricSpectrum.FunctionSpectrumSanity

/-- Every transposition of `Fin (m + 1)` is a product of adjacent transpositions. -/
theorem swap_mem_closure_adjacentSwaps (m : ℕ) (i j : Fin (m + 1)) :
    Equiv.swap i j ∈ Submonoid.closure
      (Set.range fun a : Fin m => Equiv.swap a.castSucc a.succ) := by
  have key : ∀ (d a : ℕ) (ha : a + d + 1 < m + 1), Equiv.swap (⟨a, by omega⟩ : Fin (m + 1))
      ⟨a + d + 1, ha⟩ ∈ Submonoid.closure
        (Set.range fun a : Fin m => Equiv.swap a.castSucc a.succ) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      exact Submonoid.subset_closure ⟨⟨a, by omega⟩, rfl⟩
    | succ d ih =>
      intro a ha
      have hs : Equiv.swap (⟨a + d + 1, by omega⟩ : Fin (m + 1)) ⟨a + d + 2, by omega⟩ ∈
          Submonoid.closure (Set.range fun a : Fin m => Equiv.swap a.castSucc a.succ) :=
        Submonoid.subset_closure ⟨⟨a + d + 1, by omega⟩, rfl⟩
      have e : Equiv.swap (⟨a, by omega⟩ : Fin (m + 1)) ⟨a + (d + 1) + 1, ha⟩ =
          Equiv.swap (⟨a + d + 1, by omega⟩ : Fin (m + 1)) ⟨a + d + 2, by omega⟩ *
            Equiv.swap ⟨a, by omega⟩ ⟨a + d + 1, by omega⟩ *
              (Equiv.swap (⟨a + d + 1, by omega⟩ : Fin (m + 1)) ⟨a + d + 2, by omega⟩)⁻¹ := by
        rw [← Equiv.swap_apply_apply]
        congr 1
        · rw [Equiv.swap_apply_of_ne_of_ne] <;> simp only [ne_eq, Fin.mk.injEq] <;> omega
        · rw [Equiv.swap_apply_left]
          ext
          simp only
          omega
      rw [e, Equiv.swap_inv]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hs (ih a (by omega))) hs
  rcases lt_trichotomy i j with h | h | h
  · have := key (j - i - 1) i (by omega)
    convert this using 2
    ext
    simp only
    omega
  · subst h
    rw [Equiv.swap_self]
    exact Submonoid.one_mem _
  · have := key (i - j - 1) j (by omega)
    rw [Equiv.swap_comm]
    convert this using 2
    ext
    simp only
    omega

/-- Adjacent transpositions generate `Σ_{m+1}` as a monoid. -/
theorem closure_adjacentSwaps_eq_top (m : ℕ) :
    Submonoid.closure (Set.range fun a : Fin m => Equiv.swap a.castSucc a.succ) = ⊤ := by
  refine eq_top_iff.2 fun σ _ => ?_
  have key : ∀ (k : ℕ) (σ : Equiv.Perm (Fin (m + 1))), (∀ x : Fin (m + 1), k ≤ x.val → σ x = x) →
      σ ∈ Submonoid.closure (Set.range fun a : Fin m => Equiv.swap a.castSucc a.succ) := by
    intro k
    induction k with
    | zero =>
      intro σ hσ
      have : σ = 1 := Equiv.ext fun x => hσ x (Nat.zero_le _)
      rw [this]
      exact Submonoid.one_mem _
    | succ k ih =>
      intro σ hσ
      by_cases hk : k < m + 1
      · let c : Fin (m + 1) := ⟨k, hk⟩
        have hτ : Equiv.swap (σ c) c * σ ∈
            Submonoid.closure (Set.range fun a : Fin m => Equiv.swap a.castSucc a.succ) := by
          refine ih _ fun x hx => ?_
          rcases Nat.lt_or_ge k x.val with hx' | hx'
          · have h1 : σ x = x := hσ x hx'
            have h2 : x ≠ c := fun e => by rw [e] at hx'; exact lt_irrefl _ hx'
            have h3 : x ≠ σ c := fun e => h2 (σ.injective (by rw [← e, h1]))
            rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne h3 h2]
          · have : x = c := Fin.ext (by simp only [c]; omega)
            rw [this, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have e : σ = Equiv.swap (σ c) c * (Equiv.swap (σ c) c * σ) := by
          rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [e]
        exact Submonoid.mul_mem _ (swap_mem_closure_adjacentSwaps m _ _) hτ
      · exact ih σ fun x hx => hσ x (by have := x.isLt; omega)
  exact key (m + 1) σ fun x hx => absurd x.isLt (by omega)

/-- `α ≫ (A ◁ τ) ≫ α⁻¹` is natural in `A`. -/
theorem assoc_whisker_braid_natural_assoc {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {A B Z : C} (X : C) (f : A ⟶ B)
    (g : (B ⊗ X) ⊗ X ⟶ Z) :
    (α_ A X X).hom ≫ (A ◁ (β_ X X).hom) ≫ (α_ A X X).inv ≫ ((f ▷ X) ▷ X) ≫ g =
      ((f ▷ X) ▷ X) ≫ (α_ B X X).hom ≫ (B ◁ (β_ X X).hom) ≫ (α_ B X X).inv ≫ g := by
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc]

/-- The power of Exercise E.I.19, parenthesised to the left: `X^(1) = X`,
`X^(n+1) = X^(n) ⊗ X` (and `𝟙` at `0`). -/
def exerciseTensorPow {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | 1 => X
  | n + 2 => exerciseTensorPow X (n + 1) ⊗ X

/-- The swaps of Exercise E.I.19 on the left-nested power: `t₁ = τ_{X,X}` on `X ⊗ X`;
`tᵢ ⊗ X` below the last place; the last one `α ≫ (X^(n-2) ◁ τ_{X,X}) ≫ α⁻¹` (`0`-indexed). -/
def exerciseTensorPowSwap {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) :
    (n i : ℕ) → i + 1 < n → (exerciseTensorPow X n ⟶ exerciseTensorPow X n)
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | 2, 0, _ => (β_ X X).hom
  | 2, _ + 1, h => absurd h (by omega)
  | n + 3, i, _ =>
    if hi : i + 1 < n + 2 then exerciseTensorPowSwap X (n + 2) i hi ▷ X
    else (α_ (exerciseTensorPow X (n + 1)) X X).hom ≫ (exerciseTensorPow X (n + 1) ◁ (β_ X X).hom) ≫
      (α_ (exerciseTensorPow X (n + 1)) X X).inv

/-- `X^(m+1) ⊗ X ≅ X^(m+2)` for the right-nested power, by associators. -/
def rightTensorPowSnoc {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) :
    (m : ℕ) → rightTensorPow X (m + 1) ⊗ X ≅ rightTensorPow X (m + 2)
  | 0 => Iso.refl _
  | m + 1 => α_ X (rightTensorPow X (m + 1)) X ≪≫ whiskerLeftIso X (rightTensorPowSnoc X m)

/-- The coherence isomorphism from the left-nested power of Exercise E.I.19 to
`rightTensorPow`. -/
def exerciseToRightTensorPow {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) :
    (n : ℕ) → exerciseTensorPow X n ≅ rightTensorPow X n
  | 0 => Iso.refl _
  | 1 => Iso.refl _
  | n + 2 => whiskerRightIso (exerciseToRightTensorPow X (n + 1)) X ≪≫ rightTensorPowSnoc X n

/-- `rightTensorPowSnoc` carries `tᵢ ▷ X` to `tᵢ`. -/
theorem rightTensorPowSnoc_swap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) : ∀ (m i : ℕ) (h : i + 1 < m + 1),
    (rightTensorPowSwap X (m + 1) i h ▷ X) ≫ (rightTensorPowSnoc X m).hom =
      (rightTensorPowSnoc X m).hom ≫ rightTensorPowSwap X (m + 2) i (by omega)
  | 0, _, h => absurd h (by omega)
  | 1, 0, _ => by
      change ((β_ X X).hom ▷ X) ≫ ((α_ X X X).hom ≫ (X ◁ 𝟙 _)) =
        ((α_ X X X).hom ≫ (X ◁ 𝟙 _)) ≫ ((α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom)
      monoidal
  | m + 2, 0, _ => by
      change ((α_ X X (rightTensorPow X (m + 1))).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom) ▷ X ≫
          ((α_ X (X ⊗ rightTensorPow X (m + 1)) X).hom ≫
            (X ◁ ((α_ X (rightTensorPow X (m + 1)) X).hom ≫ (X ◁ (rightTensorPowSnoc X m).hom)))) =
        ((α_ X (X ⊗ rightTensorPow X (m + 1)) X).hom ≫
            (X ◁ ((α_ X (rightTensorPow X (m + 1)) X).hom ≫ (X ◁ (rightTensorPowSnoc X m).hom)))) ≫
          ((α_ X X (rightTensorPow X (m + 2))).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom)
      simp only [whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      monoidal
  | 1, _ + 1, h => absurd h (by omega)
  | m + 2, i + 1, h => by
      change ((X ◁ rightTensorPowSwap X (m + 2) i (by omega)) ▷ X) ≫
          ((α_ X (rightTensorPow X (m + 2)) X).hom ≫ (X ◁ (rightTensorPowSnoc X (m + 1)).hom)) =
        ((α_ X (rightTensorPow X (m + 2)) X).hom ≫ (X ◁ (rightTensorPowSnoc X (m + 1)).hom)) ≫
          (X ◁ rightTensorPowSwap X (m + 3) i (by omega))
      rw [← Category.assoc, associator_naturality_middle, Category.assoc, ← whiskerLeft_comp,
        rightTensorPowSnoc_swap X (m + 1) i (by omega), whiskerLeft_comp, Category.assoc]

/-- `rightTensorPowSnoc` twice carries the swap of the last two factors to the last `tᵢ`. -/
theorem rightTensorPowSnoc_last {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) : ∀ m : ℕ,
    ((α_ (rightTensorPow X (m + 1)) X X).hom ≫ (rightTensorPow X (m + 1) ◁ (β_ X X).hom) ≫
        (α_ (rightTensorPow X (m + 1)) X X).inv) ≫ ((rightTensorPowSnoc X m).hom ▷ X) ≫
      (rightTensorPowSnoc X (m + 1)).hom =
    ((rightTensorPowSnoc X m).hom ▷ X) ≫ (rightTensorPowSnoc X (m + 1)).hom ≫
      rightTensorPowSwap X (m + 3) (m + 1) (by omega)
  | 0 => by
      change ((α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv) ≫ (𝟙 _ ▷ X) ≫
          ((α_ X X X).hom ≫ (X ◁ 𝟙 _)) =
        (𝟙 _ ▷ X) ≫ ((α_ X X X).hom ≫ (X ◁ 𝟙 _)) ≫ (X ◁ (β_ X X).hom)
      monoidal
  | m + 1 => by
      have ih := rightTensorPowSnoc_last X m
      change ((α_ (X ⊗ rightTensorPow X (m + 1)) X X).hom ≫
            ((X ⊗ rightTensorPow X (m + 1)) ◁ (β_ X X).hom) ≫
            (α_ (X ⊗ rightTensorPow X (m + 1)) X X).inv) ≫
          (((α_ X (rightTensorPow X (m + 1)) X).hom ≫ (X ◁ (rightTensorPowSnoc X m).hom)) ▷ X) ≫
          ((α_ X (rightTensorPow X (m + 2)) X).hom ≫ (X ◁ (rightTensorPowSnoc X (m + 1)).hom)) =
        (((α_ X (rightTensorPow X (m + 1)) X).hom ≫ (X ◁ (rightTensorPowSnoc X m).hom)) ▷ X) ≫
          ((α_ X (rightTensorPow X (m + 2)) X).hom ≫ (X ◁ (rightTensorPowSnoc X (m + 1)).hom)) ≫
          (X ◁ rightTensorPowSwap X (m + 3) (m + 1) (by omega))
      calc _ = ((α_ X (rightTensorPow X (m + 1)) X).hom ▷ X) ≫
            (α_ X (rightTensorPow X (m + 1) ⊗ X) X).hom ≫
            (X ◁ (((α_ (rightTensorPow X (m + 1)) X X).hom ≫
              (rightTensorPow X (m + 1) ◁ (β_ X X).hom) ≫
              (α_ (rightTensorPow X (m + 1)) X X).inv) ≫ ((rightTensorPowSnoc X m).hom ▷ X) ≫
              (rightTensorPowSnoc X (m + 1)).hom)) := by monoidal
        _ = ((α_ X (rightTensorPow X (m + 1)) X).hom ▷ X) ≫
            (α_ X (rightTensorPow X (m + 1) ⊗ X) X).hom ≫
            (X ◁ (((rightTensorPowSnoc X m).hom ▷ X) ≫ (rightTensorPowSnoc X (m + 1)).hom ≫
              rightTensorPowSwap X (m + 3) (m + 1) (by omega))) := by rw [ih]
        _ = _ := by monoidal

/-- Uniqueness for every `n`: two `Σn`-actions on `X^(n)` in which each adjacent transposition acts
by `tᵢ` are equal, since adjacent transpositions generate `Σn`.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem TensorPowPermAction.subsingleton {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) (n : ℕ) : Subsingleton (TensorPowPermAction X n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain _ | m := n
  · have : a = b := MonoidHom.ext fun γ => by
      rw [Subsingleton.elim γ 1, map_one, map_one]
    subst this
    rfl
  · have : a = b := by
      refine MonoidHom.eq_of_eqOn_denseM (closure_adjacentSwaps_eq_top m) ?_
      rintro _ ⟨i, rfl⟩
      change a (Equiv.swap i.castSucc i.succ) = b (Equiv.swap i.castSucc i.succ)
      refine Iso.ext ?_
      have e : Equiv.swap i.castSucc i.succ =
          Equiv.swap (⟨i, by omega⟩ : Fin (m + 1)) ⟨i + 1, by omega⟩ := rfl
      rw [e, ha i (by omega), hb i (by omega)]
    subst this
    rfl

/-- The Coxeter relation `tᵢ ≫ tᵢ = 𝟙` on `X^(n)` in a symmetric monoidal category, for all `n, i`.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem tensorPowSwap_comp_self {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) : ∀ (n i : ℕ) (h : i + 1 < n),
    rightTensorPowSwap X n i h ≫ rightTensorPowSwap X n i h = 𝟙 (rightTensorPow X n)
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | 2, 0, _ => SymmetricCategory.symmetry X X
  | 2, _ + 1, h => absurd h (by omega)
  | n + 3, 0, _ => by
      change ((α_ X X (rightTensorPow X (n + 1))).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom) ≫
        ((α_ X X (rightTensorPow X (n + 1))).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom) = 𝟙 _
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  | n + 3, i + 1, h => by
      change (X ◁ rightTensorPowSwap X (n + 2) i (by omega)) ≫
        (X ◁ rightTensorPowSwap X (n + 2) i (by omega)) = 𝟙 _
      rw [← whiskerLeft_comp, tensorPowSwap_comp_self X (n + 2) i (by omega), whiskerLeft_id]

/-- The Coxeter relation `tᵢ tⱼ = tⱼ tᵢ` for `i + 2 ≤ j` on `X^(n)`, with only a braiding.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem tensorPowSwap_comm_far {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) : ∀ (n i j : ℕ), i + 2 ≤ j → ∀ (hi : i + 1 < n) (hj : j + 1 < n),
    rightTensorPowSwap X n i hi ≫ rightTensorPowSwap X n j hj =
      rightTensorPowSwap X n j hj ≫ rightTensorPowSwap X n i hi
  | 0, _, _, _, h, _ => absurd h (by omega)
  | 1, _, _, _, h, _ => absurd h (by omega)
  | 2, _, _, _, _, hj => absurd hj (by omega)
  | 3, _, _, _, _, hj => absurd hj (by omega)
  | n + 4, 0, 0, hij, _, _ => absurd hij (by omega)
  | n + 4, 0, 1, hij, _, _ => absurd hij (by omega)
  | n + 4, 0, j + 2, _, _, _ => by
      change ((α_ X X (rightTensorPow X (n + 2))).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom) ≫
          (X ◁ X ◁ rightTensorPowSwap X (n + 2) j (by omega)) =
        (X ◁ X ◁ rightTensorPowSwap X (n + 2) j (by omega)) ≫
          ((α_ X X (rightTensorPow X (n + 2))).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom)
      simp only [Category.assoc, ← associator_naturality_right, ← whisker_exchange_assoc,
        associator_inv_naturality_right_assoc]
  | n + 4, i + 1, j + 1, hij, hi, hj => by
      change (X ◁ rightTensorPowSwap X (n + 3) i (by omega)) ≫
          (X ◁ rightTensorPowSwap X (n + 3) j (by omega)) =
        (X ◁ rightTensorPowSwap X (n + 3) j (by omega)) ≫
          (X ◁ rightTensorPowSwap X (n + 3) i (by omega))
      rw [← whiskerLeft_comp, tensorPowSwap_comm_far X (n + 3) i j (by omega), whiskerLeft_comp]

/-- The braid relation `tᵢ tᵢ₊₁ tᵢ = tᵢ₊₁ tᵢ tᵢ₊₁` on `X^(n)` for all `n` and `i + 2 < n`, with only
a braiding (the hexagons, through the Yang–Baxter equation).
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem tensorPowSwap_braid {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) : ∀ (n i : ℕ) (h : i + 2 < n),
    rightTensorPowSwap X n i (by omega) ≫ rightTensorPowSwap X n (i + 1) h ≫
        rightTensorPowSwap X n i (by omega) =
      rightTensorPowSwap X n (i + 1) h ≫ rightTensorPowSwap X n i (by omega) ≫
        rightTensorPowSwap X n (i + 1) h
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | 2, _, h => absurd h (by omega)
  | 3, _ + 1, h => absurd h (by omega)
  | 3, 0, _ => by
      change ((α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom) ≫ (X ◁ (β_ X X).hom) ≫
          ((α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom) =
        (X ◁ (β_ X X).hom) ≫ ((α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom) ≫
          (X ◁ (β_ X X).hom)
      simpa only [Category.assoc] using BraidedCategory.yang_baxter X X X
  | n + 4, 0, _ => by
      let Q := rightTensorPow X (n + 1)
      change ((α_ X X (X ⊗ Q)).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom) ≫
          (X ◁ ((α_ X X Q).inv ≫ ((β_ X X).hom ▷ Q) ≫ (α_ X X Q).hom)) ≫
          ((α_ X X (X ⊗ Q)).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom) =
        (X ◁ ((α_ X X Q).inv ≫ ((β_ X X).hom ▷ Q) ≫ (α_ X X Q).hom)) ≫
          ((α_ X X (X ⊗ Q)).inv ≫ ((β_ X X).hom ▷ _) ≫ (α_ X X _).hom) ≫
          (X ◁ ((α_ X X Q).inv ≫ ((β_ X X).hom ▷ Q) ≫ (α_ X X Q).hom))
      calc _ = (X ◁ (α_ X X Q).inv) ≫ (α_ X (X ⊗ X) Q).inv ≫
            (((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
              X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom) ▷ Q) ≫
            (α_ X (X ⊗ X) Q).hom ≫ (X ◁ (α_ X X Q).hom) := by monoidal
        _ = (X ◁ (α_ X X Q).inv) ≫ (α_ X (X ⊗ X) Q).inv ≫
            ((X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫
              (α_ X X X).hom ≫ X ◁ (β_ X X).hom) ▷ Q) ≫
            (α_ X (X ⊗ X) Q).hom ≫ (X ◁ (α_ X X Q).hom) := by
          rw [BraidedCategory.yang_baxter]
        _ = _ := by monoidal
  | n + 4, i + 1, h => by
      change (X ◁ rightTensorPowSwap X (n + 3) i (by omega)) ≫
          (X ◁ rightTensorPowSwap X (n + 3) (i + 1) (by omega)) ≫
          (X ◁ rightTensorPowSwap X (n + 3) i (by omega)) =
        (X ◁ rightTensorPowSwap X (n + 3) (i + 1) (by omega)) ≫
          (X ◁ rightTensorPowSwap X (n + 3) i (by omega)) ≫
          (X ◁ rightTensorPowSwap X (n + 3) (i + 1) (by omega))
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, tensorPowSwap_braid X (n + 3) i (by omega),
        whiskerLeft_comp, whiskerLeft_comp]

/-- Exercise E.I.19 against the Lean: the coherence isomorphism from the left-nested power of the
exercise to `rightTensorPow` carries the exercise's `t_{i+1}` to `rightTensorPowSwap X n i`, for all
`n, i`, with only a braiding: the two bracketings give conjugate swaps.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a. -/
theorem exerciseTensorPowSwap_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) : ∀ (n i : ℕ) (h : i + 1 < n),
    exerciseTensorPowSwap X n i h ≫ (exerciseToRightTensorPow X n).hom =
      (exerciseToRightTensorPow X n).hom ≫ rightTensorPowSwap X n i h
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | 2, _ + 1, h => absurd h (by omega)
  | 2, 0, _ => by
      change (β_ X X).hom ≫ ((𝟙 X ▷ X) ≫ 𝟙 _) = ((𝟙 X ▷ X) ≫ 𝟙 _) ≫ (β_ X X).hom
      monoidal
  | n + 3, i, h => by
      by_cases hi : i + 1 < n + 2
      · change (if hi : i + 1 < n + 2 then exerciseTensorPowSwap X (n + 2) i hi ▷ X
            else (α_ (exerciseTensorPow X (n + 1)) X X).hom ≫
              (exerciseTensorPow X (n + 1) ◁ (β_ X X).hom) ≫
              (α_ (exerciseTensorPow X (n + 1)) X X).inv) ≫
            (((exerciseToRightTensorPow X (n + 2)).hom ▷ X) ≫ (rightTensorPowSnoc X (n + 1)).hom) =
          (((exerciseToRightTensorPow X (n + 2)).hom ▷ X) ≫ (rightTensorPowSnoc X (n + 1)).hom) ≫
            rightTensorPowSwap X (n + 3) i h
        rw [dif_pos hi, ← comp_whiskerRight_assoc, exerciseTensorPowSwap_comp X (n + 2) i hi,
          comp_whiskerRight_assoc, rightTensorPowSnoc_swap X (n + 1) i hi, Category.assoc]
      · obtain rfl : i = n + 1 := by omega
        change (if hi : n + 1 + 1 < n + 2 then exerciseTensorPowSwap X (n + 2) (n + 1) hi ▷ X
            else (α_ (exerciseTensorPow X (n + 1)) X X).hom ≫
              (exerciseTensorPow X (n + 1) ◁ (β_ X X).hom) ≫
              (α_ (exerciseTensorPow X (n + 1)) X X).inv) ≫
            (((((exerciseToRightTensorPow X (n + 1)).hom ▷ X) ≫ (rightTensorPowSnoc X n).hom) ▷ X) ≫
              (rightTensorPowSnoc X (n + 1)).hom) =
          (((((exerciseToRightTensorPow X (n + 1)).hom ▷ X) ≫ (rightTensorPowSnoc X n).hom) ▷ X) ≫
              (rightTensorPowSnoc X (n + 1)).hom) ≫ rightTensorPowSwap X (n + 3) (n + 1) h
        rw [dif_neg hi]
        change ((α_ (exerciseTensorPow X (n + 1)) X X).hom ≫
            (exerciseTensorPow X (n + 1) ◁ (β_ X X).hom) ≫
            (α_ (exerciseTensorPow X (n + 1)) X X).inv) ≫
            ((((exerciseToRightTensorPow X (n + 1)).hom ▷ X) ≫ (rightTensorPowSnoc X n).hom) ▷ X) ≫
              (rightTensorPowSnoc X (n + 1)).hom =
          (((((exerciseToRightTensorPow X (n + 1)).hom ▷ X) ≫ (rightTensorPowSnoc X n).hom) ▷ X) ≫
              (rightTensorPowSnoc X (n + 1)).hom) ≫ rightTensorPowSwap X (n + 3) (n + 1) h
        rw [comp_whiskerRight]
        have hB := rightTensorPowSnoc_last X n
        simp only [Category.assoc] at hB
        simp only [Category.assoc]
        rw [assoc_whisker_braid_natural_assoc, hB]

end SSet.SymmetricSpectrum.FunctionSpectrumSanity

