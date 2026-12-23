import Canon.LanglandsStatement.StackLine

/-!
# The gerbe of square roots of a line

A point of the gerbe over a point `a` of a prestack is an invertible module with a bilinear
pairing to the line at `a` that gives an isomorphism from its tensor square. A morphism is a
morphism of points with a semilinear map of the roots that spans and respects the pairings.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry

section Semilinear

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* S} {τ : S →+* T}
  {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module T P]

/-- A semilinear map between invertible modules whose image spans is a base change: semilinear
maps out of its source factor through it in exactly one way. -/
theorem existsUnique_semilinear_factor [Module.Invertible R M] [Module.Invertible S N]
    (f : M →+ N) (hf : ∀ r x, f (r • x) = σ r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) (f' : M →+ P)
    (hf' : ∀ r x, f' (r • x) = τ (σ r) • f' x) :
    ∃! h : N →+ P, (∀ s y, h (s • y) = τ s • h y) ∧ ∀ x, h (f x) = f' x := by
  let _ : Algebra R S := σ.toAlgebra
  let _ : Module R N := Module.compHom N σ
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ => rfl
  let fl : M →ₗ[R] N := { toFun := f, map_add' := f.map_add, map_smul' := hf }
  let e : S ⊗[R] M →ₗ[S] N := fl.liftBaseChange S
  have hsurj : Function.Surjective e := LinearMap.range_eq_top.1 <| top_unique <|
    hspan ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun x => ⟨1 ⊗ₜ x, by simp [e, fl]⟩)
  let e' := LinearEquiv.ofBijective e (Module.Invertible.bijective_of_surjective hsurj)
  let Φ : S ⊗[R] M →+ P := TensorProduct.liftAddHom
    { toFun := fun s =>
        { toFun := fun x => τ s • f' x
          map_zero' := by simp
          map_add' := fun x y => by simp [smul_add] }
      map_zero' := by ext; simp
      map_add' := fun s t => by ext; simp [add_smul] }
    fun r s x => by
      simp [hf', smul_smul, Algebra.smul_def, mul_comm, RingHom.algebraMap_toAlgebra]
  have hΦ : ∀ (s : S) (z : S ⊗[R] M), Φ (s • z) = τ s • Φ z := fun s z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t x => simp [Φ, smul_tmul', smul_smul]
    | add z w hz hw => simp [smul_add, hz, hw]
  refine ⟨Φ.comp e'.symm.toLinearMap.toAddMonoidHom, ⟨fun s y => ?_, fun x => ?_⟩, ?_⟩
  · simp [hΦ]
  · have hx : e'.symm (f x) = 1 ⊗ₜ[R] x := e'.injective (by simp [e', e, fl])
    simp [hx, Φ]
  · rintro h ⟨hs, hh⟩
    ext y
    obtain ⟨z, rfl⟩ := e'.surjective y
    simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.symm_apply_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t x =>
      simp only [e', LinearEquiv.ofBijective_apply, e, LinearMap.liftBaseChange_tmul, hs]
      simp [Φ, fl, hh]
    | add z w hz hw => simp [hz, hw]

/-- Two semilinear maps that agree on a spanning set agree. -/
theorem semilinear_ext {s : Set N} (hs : Submodule.span S s = ⊤) {g h : N →+ P}
    (hg : ∀ a y, g (a • y) = τ a • g y) (hh : ∀ a y, h (a • y) = τ a • h y)
    (e : Set.EqOn g h s) : g = h := by
  ext y
  have hy : y ∈ Submodule.span S s := hs ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => exact e hy
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hg, hh, hx]

/-- The composite of semilinear maps with spanning images has spanning image. -/
theorem span_range_comp {f : M →+ N} (hspan : Submodule.span S (Set.range f) = ⊤) {g : N →+ P}
    (hg : ∀ a y, g (a • y) = τ a • g y) (hspan' : Submodule.span T (Set.range g) = ⊤) :
    Submodule.span T (Set.range fun x => g (f x)) = ⊤ := by
  refine top_unique (hspan' ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ Submodule.span S (Set.range f) := hspan ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    exact Submodule.subset_span ⟨x, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa [hg] using Submodule.smul_mem _ _ hx

end Semilinear

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} (L : StackLine X)

/-- A point of the gerbe of square roots of a line: a point of the prestack, an invertible
module over its algebra and an isomorphism from its tensor square to the line there, given as a
bilinear pairing.

See more: glc-i-construction-functor p.9 -/
structure SquareRootPoint where
  /-- The point of the prestack. -/
  point : X.obj
  /-- The square root. -/
  root : ModuleCat.{u} (X.p.obj point)
  invertible : Module.Invertible (X.p.obj point) root
  /-- The pairing of the root with itself. -/
  square : root →ₗ[X.p.obj point] root →ₗ[X.p.obj point] L.module point
  square_surjective : Function.Surjective (TensorProduct.lift square)

instance (P : SquareRootPoint L) : Module.Invertible (X.p.obj P.point) P.root :=
  P.invertible

namespace SquareRootPoint

variable {L}

/-- A morphism of points of the gerbe.

See more: glc-i-construction-functor p.9 -/
structure Hom (P Q : SquareRootPoint L) where
  /-- The morphism of points of the prestack. -/
  point : P.point ⟶ Q.point
  /-- The map of roots. -/
  root : P.root →+ Q.root
  root_smul (r : X.p.obj P.point) (x : P.root) :
    root (r • x) = (X.p.map point).hom r • root x
  span_range_root : Submodule.span (X.p.obj Q.point) (Set.range root) = ⊤
  map_square (x y : P.root) : L.map point (P.square x y) = Q.square (root x) (root y)

@[ext]
theorem Hom.ext {P Q : SquareRootPoint L} {f g : Hom P Q} (h : f.point = g.point)
    (h' : f.root = g.root) : f = g := by
  cases f; cases g; cases h; cases h'; rfl

instance category : Category.{u} (SquareRootPoint L) where
  Hom := Hom
  id P :=
    { point := 𝟙 _
      root := AddMonoidHom.id _
      root_smul := fun r x => by simp
      span_range_root := by simp
      map_square := fun x y => L.map_id _ _ }
  comp f g :=
    { point := f.point ≫ g.point
      root := g.root.comp f.root
      root_smul := fun r x => by simp [f.root_smul, g.root_smul]
      span_range_root := span_range_comp f.span_range_root g.root_smul g.span_range_root
      map_square := fun x y => by simp [L.map_comp, f.map_square, g.map_square] }
  id_comp f := Hom.ext (Category.id_comp _) (AddMonoidHom.comp_id _)
  comp_id f := Hom.ext (Category.comp_id _) (AddMonoidHom.id_comp _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) rfl

@[simp]
theorem id_point (P : SquareRootPoint L) : Hom.point (𝟙 P) = 𝟙 P.point := rfl

@[simp]
theorem id_root (P : SquareRootPoint L) (x : P.root) : Hom.root (𝟙 P) x = x := rfl

@[simp]
theorem comp_point {P Q T : SquareRootPoint L} (f : P ⟶ Q) (g : Q ⟶ T) :
    Hom.point (f ≫ g) = f.point ≫ g.point := rfl

@[simp]
theorem comp_root {P Q T : SquareRootPoint L} (f : P ⟶ Q) (g : Q ⟶ T) (x : P.root) :
    Hom.root (f ≫ g) x = g.root (f.root x) := rfl

variable (L) in
/-- The algebra of a point of the gerbe. -/
def base : SquareRootPoint L ⥤ CommAlgCat.{u} k where
  obj P := X.p.obj P.point
  map m := X.p.map m.point
  map_id _ := X.p.map_id _
  map_comp f g := X.p.map_comp f.point g.point

theorem exists_lift (P : SquareRootPoint L) {S : CommAlgCat.{u} k}
    (f : X.p.obj P.point ⟶ S) :
    ∃ (Q : SquareRootPoint L) (m : P ⟶ Q), (base L).IsHomLift f m := by
  obtain ⟨b, φ, hφ⟩ := X.exists_lift P.point f
  let σ : X.p.obj P.point →+* X.p.obj b := (X.p.map φ).hom.toRingHom
  let _ : Algebra (X.p.obj P.point) (X.p.obj b) := σ.toAlgebra
  let N := ModuleCat.of (X.p.obj b) ((X.p.obj b) ⊗[X.p.obj P.point] P.root)
  let _ : Module (X.p.obj P.point) (L.module b) := Module.compHom _ σ
  have : IsScalarTower (X.p.obj P.point) (X.p.obj b) (L.module b) :=
    .of_algebraMap_smul fun _ _ => rfl
  let Lφ : L.module P.point →ₗ[X.p.obj P.point] L.module b :=
    { toFun := L.map φ, map_add' := (L.map φ).map_add, map_smul' := L.map_smul φ }
  let sq : P.root →ₗ[X.p.obj P.point] P.root →ₗ[X.p.obj P.point] L.module b :=
    P.square.compr₂ Lφ
  let inner : P.root →ₗ[X.p.obj P.point] (N →ₗ[X.p.obj b] L.module b) :=
    { toFun := fun x => (sq x).liftBaseChange (X.p.obj b)
      map_add' := fun x y => by ext z; simp
      map_smul' := fun r x => by ext z; simp }
  let square : N →ₗ[X.p.obj b] N →ₗ[X.p.obj b] L.module b :=
    inner.liftBaseChange (X.p.obj b)
  let root : P.root →+ N :=
    { toFun := fun x => 1 ⊗ₜ x
      map_zero' := tmul_zero _ _
      map_add' := tmul_add _ }
  have key : ∀ x y, square (root x) (root y) = L.map φ (P.square x y) := fun x y => by
    simp [square, root, inner, sq, Lφ, N]
  have hsurj : Function.Surjective (TensorProduct.lift square) := by
    refine LinearMap.range_eq_top.1 (top_unique ?_)
    rw [← L.span_range_map φ, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := P.square_surjective z
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact ⟨root x ⊗ₜ root y, by simp [key]⟩
    | add u v hu hv => simpa using Submodule.add_mem _ hu hv
  have hspan : Submodule.span (X.p.obj b) (Set.range root) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul s x =>
      have : (s ⊗ₜ[X.p.obj P.point] x : N) = s • root x := by simp [root, N, smul_tmul']
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    | add u v hu hv => exact Submodule.add_mem _ hu hv
  refine ⟨⟨b, N, inferInstanceAs (Module.Invertible _ (_ ⊗[_] _)), square, hsurj⟩,
    { point := φ
      root := root
      root_smul := fun r x => by
        change ((1 : X.p.obj b) ⊗ₜ[X.p.obj P.point] (r • x) : N) =
          σ r • ((1 : X.p.obj b) ⊗ₜ[X.p.obj P.point] x : N)
        rw [tmul_smul, smul_tmul', smul_tmul']
        rfl
      span_range_root := hspan
      map_square := fun x y => (key x y).symm }, ?_⟩
  exact IsHomLift.of_fac' (base L) f _ rfl (IsHomLift.codomain_eq X.p f φ)
    (IsHomLift.fac' X.p f φ)

theorem isStronglyCocartesian {P Q : SquareRootPoint L} (m : P ⟶ Q) :
    (base L).IsStronglyCocartesian ((base L).map m) m :=
  ClassicalPrestack.isStronglyCocartesian_of_unique _ m
      fun {T} (g : X.p.obj Q.point ⟶ X.p.obj T.point) n h => by
    replace h : X.p.map n.point = X.p.map m.point ≫ g := h
    have : X.p.IsHomLift (X.p.map m.point ≫ g) n.point := h ▸ IsHomLift.map X.p n.point
    have := X.isStronglyCocartesian m.point
    let χ := Functor.IsStronglyCocartesian.map X.p (X.p.map m.point) m.point (g := g) rfl n.point
    have e : m.point ≫ χ = n.point := Functor.IsStronglyCocartesian.fac ..
    have hg : X.p.map χ = g := (IsHomLift.eq_of_isHomLift X.p g χ).symm
    obtain ⟨h₀, ⟨hs, hfac⟩, huniq⟩ := existsUnique_semilinear_factor
      (σ := (X.p.map m.point).hom.toRingHom) (τ := (X.p.map χ).hom.toRingHom)
      m.root m.root_smul m.span_range_root n.root fun r x => by
        rw [n.root_smul, ← e, X.p.map_comp]
        rfl
    have hsq : ∀ x y, L.map χ (Q.square x y) = T.square (h₀ x) (h₀ y) := by
      have h1 : ∀ x y, L.map χ (Q.square (m.root x) y) = T.square (h₀ (m.root x)) (h₀ y) :=
          fun x y => by
        have := semilinear_ext (τ := (X.p.map χ).hom.toRingHom) m.span_range_root
          (g := (L.map χ).comp (Q.square (m.root x)).toAddMonoidHom)
          (h := (T.square (h₀ (m.root x))).toAddMonoidHom.comp h₀)
          (fun a y => by simp [L.map_smul]) (fun a y => by simp [hs])
          (by
            rintro _ ⟨z, rfl⟩
            simp [← m.map_square, ← L.map_comp, e, n.map_square, hfac])
        exact DFunLike.congr_fun this y
      intro x y
      have := semilinear_ext (τ := (X.p.map χ).hom.toRingHom) m.span_range_root
        (g := (L.map χ).comp (Q.square.flip y).toAddMonoidHom)
        (h := (T.square.flip (h₀ y)).toAddMonoidHom.comp h₀)
        (fun a z => by simp [L.map_smul]) (fun a z => by simp [hs])
        (by rintro _ ⟨z, rfl⟩; simp [h1])
      exact DFunLike.congr_fun this x
    have hspan : Submodule.span (X.p.obj T.point) (Set.range h₀) = ⊤ := by
      refine top_unique (n.span_range_root ▸ Submodule.span_mono ?_)
      rintro _ ⟨x, rfl⟩
      exact ⟨m.root x, hfac x⟩
    refine ⟨⟨χ, h₀, hs, hspan, hsq⟩, ⟨hg, Hom.ext e (AddMonoidHom.ext hfac)⟩, ?_⟩
    rintro μ ⟨hμ, hc⟩
    replace hμ : X.p.map μ.point = g := hμ
    have : X.p.IsHomLift g μ.point := hμ ▸ IsHomLift.map X.p μ.point
    have eμ : μ.point = χ :=
      Functor.IsStronglyCocartesian.map_uniq X.p (X.p.map m.point) m.point rfl n.point μ.point
        (congrArg Hom.point hc)
    refine Hom.ext eμ (huniq μ.root ⟨fun s y => ?_, fun x => ?_⟩)
    · rw [μ.root_smul, eμ]
      rfl
    · exact DFunLike.congr_fun (congrArg Hom.root hc) x

end SquareRootPoint

/-- The gerbe of square roots of a line on a prestack in groupoids.

See more: glc-i-construction-functor p.9 -/
def squareRootGerbe : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (SquareRootPoint.base L)
  exists_lift P _ f := SquareRootPoint.exists_lift P f
  isStronglyCocartesian m := SquareRootPoint.isStronglyCocartesian m

/-- The projection of the gerbe to the prestack. -/
def squareRootGerbeProj : (squareRootGerbe L).toBasedCategory ⥤ᵇ X.toBasedCategory where
  obj P := P.point
  map m := m.point
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The action of `-1` on the gerbe: the automorphism of each point that is the identity on the
prestack and negation on the root. It is a natural automorphism of the identity morphism.

See more: glc-i-construction-functor p.9 -/
def gerbeNeg : 𝟭 (squareRootGerbe L).obj ≅ 𝟭 (squareRootGerbe L).obj :=
  NatIso.ofComponents
    (fun P =>
      let ν : P ⟶ P :=
        { point := 𝟙 P.point
          root := -AddMonoidHom.id _
          root_smul := fun r x => by simp
          span_range_root := by
            rw [show Set.range (-AddMonoidHom.id P.root) = Set.univ from
              Set.eq_univ_of_forall fun x => ⟨-x, by simp⟩, Submodule.span_univ]
          map_square := fun x y => by simp [L.map_id] }
      { hom := ν
        inv := ν
        hom_inv_id := SquareRootPoint.Hom.ext (Category.id_comp _)
          (AddMonoidHom.ext fun x => neg_neg x)
        inv_hom_id := SquareRootPoint.Hom.ext (Category.id_comp _)
          (AddMonoidHom.ext fun x => neg_neg x) })
    (fun {P Q} m => SquareRootPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (AddMonoidHom.ext fun x => (m.root.map_neg x).symm))

end LanglandsStatement
