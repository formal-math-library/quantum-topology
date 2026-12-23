import Canon.AlgebraicGeometry.Stack.LocalSystem.Moduli
import Canon.CharacterStack.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.CharacterStack.PuncturedLine
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

noncomputable section

open CategoryTheory HopfAlgebra HopfAlgebra.SplitReductiveGroup AlgebraicGeometry TensorProduct

namespace LocalSystemModuliSanity

universe u

/-- Multiplication `R × R → R` is a perfect pairing. -/
instance mulIsPerfPair (R : Type*) [CommRing R] : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The empty root pairing on `(R, R)`: the root datum of `𝔾_m` when `R = ℤ`. -/
def emptyPairing (R : Type*) [CommRing R] : RootPairing Empty R R R where
  toLinearMap := LinearMap.mul R R
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root pairing. -/
def emptyBase (R : Type*) [CommRing R] : (emptyPairing R).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- With no roots the big cell is the torus: `H → k[X] → k[X][x_α : α ∈ ∅]`. -/
lemma bigCellMap_nil {k H X ι : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (torus : H →ₐ[k] AddMonoidAlgebra k X) (u : ι → (H →ₐ[k] Polynomial k))
    (h : H) : bigCellMap torus u [] [] h = MvPolynomial.C (torus h) := by
  simp only [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
  change AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
    ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X))
    (torus h) = _
  have key : AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
      ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)) =
      IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    AddMonoidAlgebra.algHom_ext (fun x => by
      rw [AddMonoidAlgebra.lift_single, one_smul, IsScalarTower.toAlgHom_apply,
        MvPolynomial.algebraMap_eq]
      rfl) (Subsingleton.elim _ _)
  rw [key, IsScalarTower.toAlgHom_apply, MvPolynomial.algebraMap_eq]

/-- The split torus `𝔾_m = Spec k[ℤ]`, split reductive with no roots. -/
def splitTorus (k : Type) [CommRing k] :
    SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyPairing ℤ
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase ℤ, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

section Sheaf

variable {k : Type u} [CommRing k]

/-- Faithfully flat descent of elements: `S → T ⇉ T ⊗_S T` is an equaliser. -/
lemma exists_eq_of_faithfullyFlat {S T : CommAlgCat.{u} k} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) (t : T)
    (ht : ∀ (T' : CommAlgCat.{u} k) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ → g₁.hom t = g₂.hom t) :
    ∃ s, f.hom s = t := by
  let _ : Algebra S T := (f.hom : S →+* T).toAlgebra
  have : Module.FaithfullyFlat S T := hf
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun r => (f.hom.commutes r).symm
  let gl : T →ₐ[k] T ⊗[S] T := Algebra.TensorProduct.includeLeft
  let gr : T →ₐ[k] T ⊗[S] T :=
    (Algebra.TensorProduct.includeRight : T →ₐ[S] T ⊗[S] T).restrictScalars k
  have key := ht (CommAlgCat.of k (T ⊗[S] T)) (CommAlgCat.ofHom gl) (CommAlgCat.ofHom gr)
    (CommAlgCat.hom_ext (AlgHom.ext fun s => by
      change f.hom s ⊗ₜ[S] (1 : T) = (1 : T) ⊗ₜ[S] f.hom s
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := S) s).trans rfl))
  obtain ⟨s, hs⟩ := ((Algebra.IsEffective.of_faithfullyFlat S T) t).1
    ((Algebra.TensorProduct.includeLeftSubRight_apply (R := S) t).trans (sub_eq_zero.2 key))
  exact ⟨s, hs⟩

/-- `G` is an fpqc sheaf of groups (faithfully flat descent, `G(0) = 1`,
`G(S₁ × S₂) = G(S₁) × G(S₂)`), the hypothesis under which `G × Y → Y` is a torsor. -/
structure IsFpqcSheaf (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Prop where
  descent {S T : CommAlgCat.{u} k} (f : S ⟶ T) (hf : (f.hom : S →+* T).FaithfullyFlat)
    (g : G.obj T) (hc : ∀ (T' : CommAlgCat.{u} k) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ →
      (G.map g₁).hom g = (G.map g₂).hom g) : ∃! g₀ : G.obj S, (G.map f).hom g₀ = g
  subsingleton (S : CommAlgCat.{u} k) [Subsingleton S] : Subsingleton (G.obj S)
  prod (S₁ S₂ : CommAlgCat.{u} k) (a : G.obj S₁) (b : G.obj S₂) :
    ∃! c : G.obj (CommAlgCat.of k (S₁ × S₂)),
      (G.map (CommAlgCat.ofHom (AlgHom.fst k S₁ S₂))).hom c = a ∧
      (G.map (CommAlgCat.ofHom (AlgHom.snd k S₁ S₂))).hom c = b

/-- A group functor with trivial values is an fpqc sheaf. -/
lemma isFpqcSheaf_of_subsingleton {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (hG : ∀ S, Subsingleton (G.obj S)) : IsFpqcSheaf G where
  descent _ _ _ _ := ⟨1, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  subsingleton S _ := hG S
  prod _ _ _ _ := ⟨1, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Post-composition `WithConv (H →ₐ S) →* WithConv (H →ₐ T)` (the body of `pointsMap`). -/
def convMap {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (φ : S →ₐ[k] T) : WithConv (H →ₐ[k] S) →* WithConv (H →ₐ[k] T) where
  toFun f := WithConv.toConv (φ.comp f.ofConv)
  map_one' := WithConv.ofConv_injective (AlgHom.ext fun _ => φ.commutes _)
  map_mul' f g := by rw [AlgHom.comp_convMul_distrib]

lemma convMap_injective {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (φ : S →ₐ[k] T) (hφ : Function.Injective φ) :
    Function.Injective (convMap (H := H) φ) := fun _ _ h =>
  WithConv.ofConv_injective (AlgHom.ext fun x =>
    hφ (congrArg (fun F : WithConv (H →ₐ[k] T) => F.ofConv x) h))

/-- `S ↦ G(S) = Points k H S` (an affine group scheme) is an fpqc sheaf. -/
lemma isFpqcSheaf_convPointsFunctor : IsFpqcSheaf (convPointsFunctor k H) where
  descent {S T} f hf g hc := by
    have hinj : Function.Injective f.hom := hf.injective
    have desc : ∀ φ : WithConv (H →ₐ[k] T), (∀ (T' : CommAlgCat.{u} k) (g₁ g₂ : T ⟶ T'),
        f ≫ g₁ = f ≫ g₂ → convMap g₁.hom φ = convMap g₂.hom φ) →
        ∃ φ₀, convMap f.hom φ₀ = φ := fun φ hφ => by
      have hr : ∀ h, φ.ofConv h ∈ f.hom.range := fun h =>
        exists_eq_of_faithfullyFlat f hf _ fun T' g₁ g₂ e =>
          congrArg (fun F : WithConv (H →ₐ[k] T') => F.ofConv h) (hφ T' g₁ g₂ e)
      refine ⟨WithConv.toConv ((AlgEquiv.ofInjective f.hom hinj).symm.toAlgHom.comp
        (φ.ofConv.codRestrict f.hom.range hr)), WithConv.ofConv_injective (AlgHom.ext fun h => ?_)⟩
      exact congrArg Subtype.val ((AlgEquiv.ofInjective f.hom hinj).apply_symm_apply
        ⟨φ.ofConv h, hr h⟩)
    obtain ⟨a, ha⟩ := desc g.val fun T' g₁ g₂ e => congrArg Units.val (hc T' g₁ g₂ e)
    obtain ⟨b, hb⟩ := desc g.inv fun T' g₁ g₂ e => by
      have h := congrArg (·⁻¹) (hc T' g₁ g₂ e)
      rw [← map_inv, ← map_inv] at h
      exact congrArg Units.val h
    have hab : a * b = 1 := convMap_injective _ hinj (by rw [map_mul, ha, hb, g.val_inv, map_one])
    have hba : b * a = 1 := convMap_injective _ hinj (by rw [map_mul, ha, hb, g.inv_val, map_one])
    refine ⟨⟨a, b, hab, hba⟩, Units.ext ha, fun g' hg' => Units.ext
      (convMap_injective _ hinj ((congrArg Units.val hg').trans ha.symm))⟩
  subsingleton S _ := ⟨fun a b => Units.ext (WithConv.ofConv_injective
    (AlgHom.ext fun _ => Subsingleton.elim _ _))⟩
  prod S₁ S₂ a b := by
    have hjoint : ∀ x y : WithConv (H →ₐ[k] (S₁ × S₂)),
        convMap (AlgHom.fst k S₁ S₂) x = convMap (AlgHom.fst k S₁ S₂) y →
        convMap (AlgHom.snd k S₁ S₂) x = convMap (AlgHom.snd k S₁ S₂) y → x = y :=
      fun x y h₁ h₂ => WithConv.ofConv_injective (AlgHom.ext fun h => Prod.ext
        (congrArg (fun F : WithConv (H →ₐ[k] S₁) => F.ofConv h) h₁)
        (congrArg (fun F : WithConv (H →ₐ[k] S₂) => F.ofConv h) h₂))
    let v : WithConv (H →ₐ[k] (S₁ × S₂)) := WithConv.toConv (a.val.ofConv.prod b.val.ofConv)
    let w : WithConv (H →ₐ[k] (S₁ × S₂)) := WithConv.toConv (a.inv.ofConv.prod b.inv.ofConv)
    have h1 : convMap (AlgHom.fst k S₁ S₂) v = a.val := rfl
    have h2 : convMap (AlgHom.snd k S₁ S₂) v = b.val := rfl
    have h3 : convMap (AlgHom.fst k S₁ S₂) w = a.inv := rfl
    have h4 : convMap (AlgHom.snd k S₁ S₂) w = b.inv := rfl
    refine ⟨⟨v, w, hjoint _ _ (by rw [map_mul, h1, h3, a.val_inv, map_one])
        (by rw [map_mul, h2, h4, b.val_inv, map_one]),
      hjoint _ _ (by rw [map_mul, h1, h3, a.inv_val, map_one])
        (by rw [map_mul, h2, h4, b.inv_val, map_one])⟩, ⟨Units.ext h1, Units.ext h2⟩, ?_⟩
    rintro c ⟨hc₁, hc₂⟩
    exact Units.ext (hjoint _ _ ((congrArg Units.val hc₁).trans h1.symm)
      ((congrArg Units.val hc₂).trans h2.symm))

end Sheaf

section Trivial

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (Y : CommAlgCat.{u} k ⥤ Type u)

/-- The total space `S ↦ G(S) × Y(S)` of the trivial torsor over `Y`. -/
abbrev trivialTotal : CommAlgCat.{u} k ⥤ Type u where
  obj S := G.obj S × Y.obj S
  map f := TypeCat.ofHom fun p => ((G.map f).hom p.1, Y.map f p.2)
  map_id _ := by ext q <;> simp only [Functor.map_id_apply] <;> rfl
  map_comp _ _ := by ext q <;> simp only [Functor.map_comp] <;> rfl

/-- The trivial `G`-torsor `G × Y → Y` over a prestack `Y`, `G` an fpqc sheaf acting by left
multiplication; over a de Rham prestack it is the trivial local system (the trivial bundle with
connection `d`).
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
def trivialTorsor (hG : IsFpqcSheaf G) : PrestackTorsor G Y where
  total := trivialTotal G Y
  proj := { app S := TypeCat.ofHom fun p => p.2, naturality _ _ _ := rfl }
  act S g p := (g * p.1, p.2)
  act_one S p := Prod.ext (one_mul p.1) rfl
  act_mul S g h p := Prod.ext (mul_assoc g h p.1) rfl
  map_act f g p := Prod.ext (map_mul (G.map f).hom g p.1) rfl
  proj_act _ _ _ := rfl
  existsUnique_act S p p' h := by
    have h' : p.2 = p'.2 := h
    refine ⟨p'.1 * p.1⁻¹, Prod.ext (inv_mul_cancel_right p'.1 p.1) h', fun g hg => ?_⟩
    have hg1 : g * p.1 = p'.1 := congrArg Prod.fst hg
    exact eq_mul_inv_of_mul_eq hg1
  locallyTrivial S y := ⟨S, 𝟙 S, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    (1, Y.map (𝟙 S) y), rfl⟩
  descent {S T} f hf y p hp hc := by
    obtain ⟨g₀, hg₀, hu⟩ := hG.descent f hf p.1 fun T' g₁ g₂ e =>
      congrArg Prod.fst (hc T' g₁ g₂ e)
    refine ⟨(g₀, y), ⟨rfl, Prod.ext hg₀ hp.symm⟩, fun q ⟨hq, hfq⟩ => Prod.ext ?_ hq⟩
    exact hu q.1 (congrArg Prod.fst hfq)
  descent_zero S _ y := by
    have := hG.subsingleton S
    exact ⟨(1, y), rfl, fun q hq => Prod.ext (Subsingleton.elim _ _) hq⟩
  descent_prod S₁ S₂ y p₁ p₂ h₁ h₂ := by
    obtain ⟨c, ⟨hc₁, hc₂⟩, hu⟩ := hG.prod S₁ S₂ p₁.1 p₂.1
    refine ⟨(c, y), ⟨rfl, Prod.ext hc₁ h₁.symm, Prod.ext hc₂ h₂.symm⟩, ?_⟩
    rintro q ⟨hq, hq₁, hq₂⟩
    exact Prod.ext (hu q.1 ⟨congrArg Prod.fst hq₁, congrArg Prod.fst hq₂⟩) hq

/-- The torsor `Y → Y` over a base with no points (every condition is vacuous). -/
def emptyTorsor (hY : ∀ S, IsEmpty (Y.obj S)) : PrestackTorsor G Y where
  total := Y
  proj := 𝟙 Y
  act _ _ p := p
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  map_act _ _ p := (hY _).elim p
  proj_act _ _ _ := rfl
  existsUnique_act _ p := (hY _).elim p
  locallyTrivial _ y := (hY _).elim y
  descent := fun _ _ y => (hY _).elim y
  descent_zero _ _ y := (hY _).elim y
  descent_prod _ _ y := (hY _).elim y

end Trivial

section DeRham

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {Y : CommAlgCat.{u} k ⥤ Type u}

/-- Characterisation: nilpotents vanish in `S_red`, so `X_dR(S) = X(S_red)` does not see them.
Catalogue: rt-def-moduli-stack-g-local-systems. -/
theorem toReduction_apply_eq_zero (S : CommAlgCat.{u} k) (x : S) (hx : IsNilpotent x) :
    (toReduction.app S).hom x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 hx)

/-- Non-instance: local sections exist over nonzero covers only: a point of `Y(S)`, `S ≠ 0`, lifts
to `P(T)` for some `T ≠ 0` (fpqc covers are faithfully flat, hence injective).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
theorem exists_nontrivial_section (P : PrestackTorsor G Y) (S : CommAlgCat.{u} k)
    [Nontrivial S] (y : Y.obj S) :
    ∃ T : CommAlgCat.{u} k, Nontrivial T ∧ Nonempty (P.total.obj T) := by
  obtain ⟨T, f, hf, p, -⟩ := P.locallyTrivial S y
  exact ⟨T, hf.injective.nontrivial, ⟨p⟩⟩

/-- Characterisation: the action is free, `g • p = p ↔ g = 1`.
Catalogue: rt-def-moduli-stack-flat-connections. -/
theorem act_eq_self_iff (P : PrestackTorsor G Y) (S : CommAlgCat.{u} k) (g : G.obj S)
    (p : P.total.obj S) : P.act S g p = p ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨g₀, -, hu⟩ := P.existsUnique_act S p p rfl
    exact (hu g h).trans (hu 1 (P.act_one S p)).symm
  · rintro rfl
    exact P.act_one S p

lemma proj_hom_app {P Q : PrestackTorsor G Y} (φ : P ⟶ Q) (S : CommAlgCat.{u} k)
    (p : P.total.obj S) : Q.proj.app S (φ.app.app S p) = P.proj.app S p :=
  congrArg (fun t : P.total ⟶ Y => t.app S p) φ.app_proj

lemma hom_app_injective {P Q : PrestackTorsor G Y} (φ : P ⟶ Q) (S : CommAlgCat.{u} k) :
    Function.Injective (φ.app.app S) := fun p p' h => by
  obtain ⟨g, hg, -⟩ := P.existsUnique_act S p p'
    (by rw [← proj_hom_app φ, ← proj_hom_app φ S p']; exact congrArg _ h)
  have h1 : Q.act S g (φ.app.app S p) = φ.app.app S p := by rw [← φ.app_act, hg, h]
  rw [(act_eq_self_iff Q S g _).1 h1, P.act_one] at hg
  exact hg

lemma hom_app_surjective {P Q : PrestackTorsor G Y} (φ : P ⟶ Q) (S : CommAlgCat.{u} k) :
    Function.Surjective (φ.app.app S) := fun q => by
  obtain ⟨T, f, hf, p, hp⟩ := P.locallyTrivial S (Q.proj.app S q)
  obtain ⟨g, hg, -⟩ := Q.existsUnique_act T (φ.app.app T p) (Q.total.map f q)
    (by rw [proj_hom_app, hp, NatTrans.naturality_apply])
  have hφ : φ.app.app T (P.act T g p) = Q.total.map f q := by rw [φ.app_act, hg]
  have hc : ∀ (T' : CommAlgCat.{u} k) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ →
      P.total.map g₁ (P.act T g p) = P.total.map g₂ (P.act T g p) := fun T' g₁ g₂ e =>
    hom_app_injective φ T' (by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hφ,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply, e])
  obtain ⟨p₀, ⟨hp₀, hfp₀⟩, -⟩ := P.descent f hf _ (P.act T g p) (by rw [P.proj_act, hp]) hc
  obtain ⟨q₀, -, hu⟩ := Q.descent f hf (Q.proj.app S q) (Q.total.map f q)
    (NatTrans.naturality_apply _ _ _) fun T' g₁ g₂ e => by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, e]
  refine ⟨p₀, (hu _ ⟨by rw [proj_hom_app, hp₀], ?_⟩).trans (hu q ⟨rfl, rfl⟩).symm⟩
  rw [← NatTrans.naturality_apply, hfp₀, hφ]

/-- Characterisation: `LS_G(R)` is a groupoid, every morphism of `G`-torsors is an isomorphism
(this uses descent: a sub-presheaf of a torsor is not a torsor).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
theorem isIso_hom {P Q : PrestackTorsor G Y} (φ : P ⟶ Q) : IsIso φ := by
  have hb : ∀ S, Function.Bijective (φ.app.app S) :=
    fun S => ⟨hom_app_injective φ S, hom_app_surjective φ S⟩
  let e : ∀ S, P.total.obj S ≃ Q.total.obj S := fun S => Equiv.ofBijective _ (hb S)
  have he : ∀ S q, φ.app.app S ((e S).symm q) = q := fun S q => (e S).apply_symm_apply q
  let ψ : Q ⟶ P :=
    { app := { app S := TypeCat.ofHom fun q => (e S).symm q
               naturality S T f := by
                 ext q
                 exact hom_app_injective φ T (by
                   change φ.app.app T ((e T).symm _) = φ.app.app T (P.total.map f ((e S).symm q))
                   rw [he, NatTrans.naturality_apply, he]
                   rfl) }
      app_proj := by
        ext S q
        change P.proj.app S ((e S).symm q) = Q.proj.app S q
        rw [← proj_hom_app φ, he]
      app_act S g q := hom_app_injective φ S (by
        change φ.app.app S ((e S).symm _) = φ.app.app S (P.act S g ((e S).symm q))
        rw [he, φ.app_act, he]) }
  refine ⟨ψ, PrestackTorsor.Hom.ext ?_, PrestackTorsor.Hom.ext ?_⟩
  · ext S p
    exact (e S).symm_apply_apply p
  · ext S q
    exact he S q

/-- Over a trivial group every fibre of a torsor is a single point. -/
lemma existsUnique_proj_of_subsingleton (hG : ∀ S, Subsingleton (G.obj S))
    (P : PrestackTorsor G Y) (S : CommAlgCat.{u} k) (y : Y.obj S) :
    ∃! p : P.total.obj S, P.proj.app S p = y := by
  have huniq : ∀ S (p p' : P.total.obj S), P.proj.app S p = P.proj.app S p' → p = p' :=
    fun S p p' h => by
      obtain ⟨g, hg, -⟩ := P.existsUnique_act S p p' h
      rwa [Subsingleton.elim g 1, P.act_one] at hg
  obtain ⟨T, f, hf, p, hp⟩ := P.locallyTrivial S y
  obtain ⟨p₀, ⟨hp₀, -⟩, -⟩ := P.descent f hf y p hp fun T' g₁ g₂ e => huniq _ _ _ (by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hp,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, e])
  exact ⟨p₀, hp₀, fun p' hp' => huniq _ _ _ (hp'.trans hp₀.symm)⟩

/-- Degenerate (`G` trivial): all `1`-torsors over `Y` are isomorphic (`LS_1(R)` is a point, as
`B1 = pt`).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
theorem nonempty_iso_of_subsingleton (hG : ∀ S, Subsingleton (G.obj S))
    (P Q : PrestackTorsor G Y) : Nonempty (P ≅ Q) := by
  choose q hq hu using existsUnique_proj_of_subsingleton hG Q
  let φ : P ⟶ Q :=
    { app := { app S := TypeCat.ofHom fun p => q S (P.proj.app S p)
               naturality S T f := by
                 ext p
                 refine (hu T _ _ ?_).symm
                 change Q.proj.app T (Q.total.map f (q S (P.proj.app S p))) = _
                 rw [NatTrans.naturality_apply, hq, ← NatTrans.naturality_apply]
                 rfl }
      app_proj := by
        ext S p
        exact hq S _
      app_act S g p := by
        rw [Subsingleton.elim g 1, P.act_one, Q.act_one] }
  have := isIso_hom φ
  exact ⟨asIso φ⟩

/-- Degenerate (`X = ∅`): `LS_G(R)` of the empty prestack has one object up to isomorphism.
Catalogue: rt-def-moduli-stack-flat-connections. -/
theorem deRhamLocalSystem_empty {X : CommAlgCat.{u} k ⥤ Type u} (R : CommAlgCat.{u} k)
    (hX : ∀ S, IsEmpty (X.obj S)) :
    Nonempty (DeRhamLocalSystem G X R) ∧ ∀ L L' : DeRhamLocalSystem G X R, Nonempty (L ≅ L') := by
  have hY : ∀ S, IsEmpty ((relativePrestack reductionFunctor X R).obj S) :=
    fun S => ⟨fun y => (hX _).false y.1⟩
  refine ⟨⟨emptyTorsor G _ hY⟩, fun L L' => ?_⟩
  let φ : L ⟶ L' :=
    { app := { app S := TypeCat.ofHom fun p => isEmptyElim (L.proj.app S p)
               naturality S _ _ := by ext p; exact isEmptyElim (L.proj.app S p) }
      app_proj := by ext S p; exact isEmptyElim (L.proj.app S p)
      app_act S _ p := isEmptyElim (L.proj.app S p) }
  have := isIso_hom φ
  exact ⟨asIso φ⟩

/-- Degenerate (`R = 0`): `LS_G(0)` lives over `Spec 0 = ∅`, so a local system has no points
over a nonzero algebra (the family is relative to `Spec R`).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
theorem isEmpty_total_of_zero {X : CommAlgCat.{u} k ⥤ Type u}
    (L : DeRhamLocalSystem G X (CommAlgCat.of k PUnit.{u + 1})) (S : CommAlgCat.{u} k)
    [Nontrivial S] : IsEmpty (L.total.obj S) := by
  refine ⟨fun p => ?_⟩
  have h := (L.proj.app S p).2.hom.map_one
  rw [show (1 : PUnit.{u + 1}) = 0 from rfl, map_zero] at h
  exact zero_ne_one h

/-- Characterisation: on a reduced algebra `S` the underlying bundle `F` of `(F, ∇)` has the same
points as `(F, ∇)` (`X(S) = X(S_red)`).
Catalogue: rt-con-moduli-space-local-systems. -/
theorem toBundle_bijective_of_isReduced {X : CommAlgCat.{u} k ⥤ Type u} {R : CommAlgCat.{u} k}
    (L : RankOneLocalSystem X R) (S : CommAlgCat.{u} k) [_root_.IsReduced S] :
    Function.Bijective (fun q : L.toBundle.total.obj S => q.1.2) := by
  have hb : Function.Bijective (toReduction.app S).hom :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => (‹_root_.IsReduced S›).eq_zero x
      (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)), Ideal.Quotient.mk_surjective⟩
  have : IsIso ((forget (CommAlgCat.{u} k)).map (toReduction.app S)) :=
    (isIso_iff_bijective _).2 hb
  have : IsIso (toReduction.app S) := isIso_of_reflects_iso _ (forget (CommAlgCat.{u} k))
  have hX : Function.Bijective (X.map (toReduction.app S)) :=
    (isIso_iff_bijective _).1 inferInstance
  refine ⟨fun q q' h => ?_, fun p => ?_⟩
  · have e := (q.2.trans (congrArg (L.proj.app S) h)).trans q'.2.symm
    have e1 : X.map (toReduction.app S) q.1.1.1 = X.map (toReduction.app S) q'.1.1.1 :=
      congrArg Prod.fst e
    have e2 : q.1.1.2 = q'.1.1.2 := by have e' := congrArg Prod.snd e; exact e'
    exact Subtype.ext (Prod.ext (Prod.ext (hX.1 e1) e2) h)
  · obtain ⟨x, hx⟩ := hX.2 (L.proj.app S p).1
    exact ⟨⟨((x, (L.proj.app S p).2), p), Prod.ext hx rfl⟩, rfl⟩

/-- Characterisation: `p` sends the trivial local system `(G × X_dR, d)` to the trivial bundle.
Catalogue: rt-con-moduli-space-local-systems. -/
theorem nonempty_toBundle_trivialTorsor_iso {X : CommAlgCat.{u} k ⥤ Type u}
    {R : CommAlgCat.{u} k} (hG : IsFpqcSheaf G) :
    Nonempty (DeRhamLocalSystem.toBundle
        (trivialTorsor G (relativePrestack reductionFunctor X R) hG) ≅
      trivialTorsor G (relativePrestack (𝟭 _) X R) hG) := by
  let φ : trivialTorsor G (relativePrestack (𝟭 _) X R) hG ⟶
      DeRhamLocalSystem.toBundle (trivialTorsor G (relativePrestack reductionFunctor X R) hG) :=
    { app := { app S := TypeCat.ofHom fun p => ⟨(p.2, (p.1, (toDeRham X R).app S p.2)), rfl⟩
               naturality S T f := by
                 ext p
                 refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
                 exact NatTrans.naturality_apply (toDeRham X R) f
                   (p : (trivialTotal G (relativePrestack (𝟭 _) X R)).obj S).2 }
      app_proj := rfl
      app_act _ _ _ := rfl }
  have := isIso_hom φ
  exact ⟨(asIso φ).symm⟩

/-- The multiplicative group `𝔾_m = Spec k[ℤ]`. -/
abbrev multGroup (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  convPointsFunctor k (AddMonoidAlgebra k ℤ)

/-- Characterisation: `p : Loc_1 → Pic` sends the trivial rank one local system `(𝒪, d)` to the
trivial line bundle `𝒪`.
Catalogue: rt-con-moduli-space-local-systems. -/
theorem nonempty_toBundle_trivialRankOne_iso (X : CommAlgCat.{u} k ⥤ Type u)
    (R : CommAlgCat.{u} k) :
    Nonempty (DeRhamLocalSystem.toBundle (X := X) (R := R)
        (trivialTorsor (multGroup k) _ isFpqcSheaf_convPointsFunctor : RankOneLocalSystem X R) ≅
      trivialTorsor (multGroup k) (relativePrestack (𝟭 _) X R) isFpqcSheaf_convPointsFunctor) :=
  nonempty_toBundle_trivialTorsor_iso _

end DeRham

section Betti

variable (H : Type) [CommRing H] [HopfAlgebra ℂ H] {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ))

/-- A scheme with no points has no complex points. -/
lemma isEmpty_complexPoints (hX : IsEmpty X) : IsEmpty (X.ComplexPoints s) :=
  ⟨fun p => hX.false (p.1.base (show PrimeSpectrum ℂ from ⟨⊥, Ideal.isPrime_bot⟩))⟩

/-- The character stack of the empty scheme is a point.
Catalogue: rt-def-character-stack-moduli-stack-local-systems. -/
theorem isEquivalence_characterStack_of_isEmpty (hX : IsEmpty X) :
    (characterStack H s).p.IsEquivalence :=
  have := isEmpty_complexPoints s hX
  CharacterStack.isEquivalence_p_of_isEmpty ℂ H (X.ComplexPoints s)

/-- If `X(ℂ)` is simply connected, the character stack is the classifying stack `BG`: its points
over `R` are all `G`-torsors over `Spec R`, trivial or not.
Catalogue: rt-def-character-stack-moduli-stack-local-systems. -/
theorem isEquivalence_characterStack_classifyingStack
    [SimplyConnectedSpace (X.ComplexPoints s)] (x : X.ComplexPoints s) :
    (show (characterStack H s).obj ⥤ (CharacterStack.classifyingStack ℂ H).obj from
      CharacterStack.toClassifyingStack ℂ H x).IsEquivalence :=
  CharacterStack.isEquivalence_toClassifyingStack ℂ H x

/-- The scheme `Spec ℂ` has one complex point. -/
instance : Unique ((Spec (.of ℂ)).ComplexPoints (𝟙 (Spec (.of ℂ)))) where
  default := ⟨𝟙 _, by simp⟩
  uniq x := Subtype.ext (by simpa using x.2)

/-- The character stack of `Spec ℂ` is the classifying stack `BG`.
Catalogue: rt-def-character-stack-moduli-stack-local-systems. -/
theorem isEquivalence_characterStack_point :
    (show (characterStack H (𝟙 (Spec (.of ℂ)))).obj ⥤ (CharacterStack.classifyingStack ℂ H).obj from
      CharacterStack.toClassifyingStack ℂ H default).IsEquivalence :=
  isEquivalence_characterStack_classifyingStack H _ _

/-- If `X(ℂ) ≠ ∅` and `G(R) ≠ 1`, the trivial local system over `R` has an automorphism over `R`
that is not the identity.
Catalogue: rt-def-character-stack-moduli-stack-local-systems. -/
theorem characterStack_exists_ne_hom (R : CommAlgCat.{0} ℂ) [Nonempty (X.ComplexPoints s)]
    [Nontrivial (AffineGroup.Points ℂ H R)] :
    ∃ (a : (characterStack H s).obj) (f g : a ⟶ a), (characterStack H s).p.obj a = R ∧
      (characterStack H s).p.map f = 𝟙 _ ∧ (characterStack H s).p.map g = 𝟙 _ ∧ f ≠ g := by
  obtain ⟨γ, hγ⟩ := exists_ne (1 : AffineGroup.Points ℂ H R)
  obtain ⟨x⟩ := ‹Nonempty (X.ComplexPoints s)›
  let φ (g : AffineGroup.Points ℂ H R) := CharacterStack.conjHom (X := X.ComplexPoints s) R
    (ρ₀ := fun _ => 1) (ρ₁ := fun _ => 1) (fun _ => g) fun _ _ => by simp
  refine ⟨_, φ γ, φ 1, rfl, rfl, rfl, fun h => hγ ?_⟩
  obtain ⟨_, _, hu⟩ := CharacterStack.existsUnique_conjHom R (φ γ) rfl
  have h1 := (hu _ ⟨_, rfl⟩).trans (hu _ ⟨_, h⟩).symm
  exact congrFun h1 (ZerothHomotopy.mk x)

/-- The local system on `X` over `R` with a given torsor on each path component and trivial
monodromy. -/
def constantObj {H : Type} [CommRing H] [HopfAlgebra ℂ H] (X : Type) [TopologicalSpace X]
    {R : CommAlgCat.{0} ℂ} (P : AffineGroup.Torsor ℂ H R) : (CharacterStack ℂ H X).obj :=
  ⟨R, fun _ => ⟨⟨P, 1⟩, fun γ => by
    rw [MonoidHom.one_apply, map_one, map_one, mul_one, inv_mul_cancel]⟩⟩

/-- An isomorphism over `R` of local systems with trivial monodromy gives a map of their
torsors over `R`. -/
theorem exists_isHom_of_iso {H : Type} [CommRing H] [HopfAlgebra ℂ H] {X : Type}
    [TopologicalSpace X] [Nonempty X] {R : CommAlgCat.{0} ℂ} {P Q : AffineGroup.Torsor ℂ H R}
    (e : Functor.Fiber.mk (p := (CharacterStack ℂ H X).p) (S := R) (a := constantObj X P) rfl ≅
      Functor.Fiber.mk (a := constantObj X Q) rfl) :
    ∃ φ, AffineGroup.Torsor.IsHom (AlgHom.id ℂ R) P Q φ := by
  obtain ⟨φ, hφ⟩ := e.hom
  have h1 : φ.1.1 = 𝟙 R :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (CharacterStack ℂ H X).p (constantObj X P)
      (constantObj X Q) (𝟙 R) φ hφ).symm
  obtain ⟨x⟩ := ‹Nonempty X›
  have h2 := (φ.2 (ZerothHomotopy.mk x)).1
  rw [h1] at h2
  exact ⟨_, h2⟩

/-- Over the functions `ℂ[t, t⁻¹]` on the punctured line the character stack of `Spec ℂ` for `μ₂`
has two local systems that are not isomorphic: the trivial one and that on the torsor of the square
roots of `t`.
Catalogue: rt-def-character-stack-moduli-stack-local-systems. -/
theorem exists_isEmpty_iso_characterStack_point :
    ∃ a b : (characterStack (MonoidAlgebra ℂ (Multiplicative (ZMod 2)))
      (𝟙 (Spec (.of ℂ)))).p.Fiber (.of ℂ (LaurentPolynomial ℂ)), IsEmpty (a ≅ b) := by
  refine ⟨.mk (a := constantObj _ (ComplementaryLemmas.PuncturedLine.torsor ℂ)) rfl,
    .mk (a := constantObj _ (.trivial ℂ _ _)) rfl, ⟨fun e => ?_⟩⟩
  obtain ⟨φ, hφ⟩ := exists_isHom_of_iso e
  exact ComplementaryLemmas.PuncturedLine.not_isHom_trivial ℂ φ hφ

end Betti

section Irreducible

lemma pointsMap_val {k H S T : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing S]
    [Algebra k S] [CommRing T] [Algebra k T] (φ : S →ₐ[k] T) (p : Points k H S) (h : H) :
    (pointsMap k H φ p).val.ofConv h = φ (p.val.ofConv h) := rfl

lemma pointsMap_pointsMap {k H R S T : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (φ : S →ₐ[k] T) (ψ : R →ₐ[k] S) (p : Points k H R) :
    pointsMap k H φ (pointsMap k H ψ p) = pointsMap k H (φ.comp ψ) p := rfl

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X]

/-- `P(λ)` is a subgroup functor: `g ∈ P(λ)(S)` maps into `P(λ)(T)` along `S ⟶ T`. -/
lemma pointsMap_mem_dynamicParabolic (t : H →ₐ[k] AddMonoidAlgebra k X) (c : X →ₗ[ℤ] ℤ)
    {S T : CommAlgCat.{u} k} (f : S ⟶ T) {g : Points k H S}
    (hg : g ∈ dynamicParabolic t c S) : pointsMap k H f.hom g ∈ dynamicParabolic t c T := by
  obtain ⟨q, hq⟩ := hg
  let Lf : LaurentPolynomial S →ₐ[k] LaurentPolynomial T := AddMonoidAlgebra.mapAlgHom ℤ f.hom
  have E1 : ((Polynomial.toLaurentAlg (R := T)).restrictScalars k).comp
      (Polynomial.mapAlgHom f.hom) =
        Lf.comp ((Polynomial.toLaurentAlg (R := S)).restrictScalars k) :=
    Polynomial.algHom_ext' (AlgHom.ext fun s => by
      change Polynomial.toLaurent (Polynomial.map _ (Polynomial.C s)) =
        Lf (Polynomial.toLaurent (Polynomial.C s))
      rw [Polynomial.map_C, Polynomial.toLaurent_C, Polynomial.toLaurent_C]
      change AddMonoidAlgebra.single 0 _ =
        AddMonoidAlgebra.mapAlgHom ℤ f.hom (AddMonoidAlgebra.single 0 s)
      rw [AddMonoidAlgebra.mapAlgHom_single]
      rfl) (by
      change Polynomial.toLaurent (Polynomial.map _ Polynomial.X) =
        Lf (Polynomial.toLaurent Polynomial.X)
      rw [Polynomial.map_X, Polynomial.toLaurent_X, Polynomial.toLaurent_X]
      change AddMonoidAlgebra.single 1 1 =
        AddMonoidAlgebra.mapAlgHom ℤ f.hom (AddMonoidAlgebra.single 1 1)
      rw [AddMonoidAlgebra.mapAlgHom_single, map_one])
  have E2 : Lf.comp (IsScalarTower.toAlgHom k S (LaurentPolynomial S)) =
      (IsScalarTower.toAlgHom k T (LaurentPolynomial T)).comp f.hom :=
    AlgHom.ext fun s => (AddMonoidAlgebra.mapAlgHom_single _ _ _).trans rfl
  have E3 : pointsMap k H Lf (torusPoint t (cocharacterPoint c (LaurentPolynomial.isUnit_T 1).unit))
      = torusPoint t (cocharacterPoint c (LaurentPolynomial.isUnit_T (R := T) 1).unit) := by
    refine Units.ext (WithConv.ofConv_injective ?_)
    change Lf.comp ((AddMonoidAlgebra.lift k _ X _).comp t) = (AddMonoidAlgebra.lift k _ X _).comp t
    rw [← AlgHom.comp_assoc]
    congr 1
    refine AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)
    simp only [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul, cocharacterPoint,
      MonoidHom.comp_apply, Units.coeHom_apply]
    have hu : Units.map (Lf : LaurentPolynomial S →* LaurentPolynomial T)
        (LaurentPolynomial.isUnit_T 1).unit = (LaurentPolynomial.isUnit_T (R := T) 1).unit :=
      Units.ext (by
        change AddMonoidAlgebra.mapAlgHom ℤ f.hom (AddMonoidAlgebra.single 1 1) =
          AddMonoidAlgebra.single 1 1
        rw [AddMonoidAlgebra.mapAlgHom_single, map_one])
    rw [← hu, zpowersHom_apply, zpowersHom_apply, ← map_zpow]
    rfl
  refine ⟨pointsMap k H (Polynomial.mapAlgHom f.hom) q, ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hq ⊢
  rw [pointsMap_pointsMap, E1, ← pointsMap_pointsMap, hq, map_mul, map_mul, map_inv, E3,
    pointsMap_pointsMap, E2, ← pointsMap_pointsMap]

/-- Characterisation: the trivial `G`-torsor over the point reduces to every `P(λ)` (the
reduction `P(λ) × pt`).
Catalogue: rt-def-irreducible-local-system-3. -/
theorem reducesTo_dynamicParabolic_trivialTorsor (t : H →ₐ[k] AddMonoidAlgebra k X)
    (c : X →ₗ[ℤ] ℤ) :
    (trivialTorsor (convPointsFunctor k H) ((Functor.const _).obj PUnit)
      isFpqcSheaf_convPointsFunctor).ReducesTo (dynamicParabolic t c) := by
  refine ⟨fun S => {p | p.1 ∈ dynamicParabolic t c S}, ?_, ?_, ?_, ?_⟩
  · intro S T f p hp
    exact pointsMap_mem_dynamicParabolic t c f hp
  · intro S g p hg hp
    exact Subgroup.mul_mem _ hg hp
  · intro S p p' hp hp' _
    exact ⟨p'.1 * p.1⁻¹, Subgroup.mul_mem _ hp' (Subgroup.inv_mem _ hp),
      Prod.ext (inv_mul_cancel_right p'.1 p.1) rfl⟩
  · intro S y
    exact ⟨S, 𝟙 S, RingHom.FaithfullyFlat.of_bijective Function.bijective_id, (1, y),
      show (1 : Points k H S) ∈ dynamicParabolic t c S from Subgroup.one_mem _, rfl⟩

end Irreducible

section GL2

open ReductivePinningSanity.GL2

variable {k : Type} [CommRing k]

/-- The cocharacter `c = (1, 0)`, `λ(t) = diag(t, 1)`, of the diagonal torus of `GL₂`. -/
abbrev c10 : XG →ₗ[ℤ] ℤ := Module.Dual.eval ℤ (ℤ × ℤ) (1, 0)

/-- The Weyl element `w = [[0, 1], [1, 0]] ∈ GL₂(k)`. -/
def weylPoint : Points k (GL2 k) k :=
  Points.ofAlgHom k _ (liftGL2 ![![0, 1], ![1, 0]] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_sub]
    exact isUnit_one.neg))

lemma lam_val {R : Type} [CommRing R] [Algebra k R] (v : Rˣ) (i j : Fin 2) :
    (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
      (cocharacterPoint c10 v)).val.ofConv (x i j) = ![![(v : R), 0], ![0, 1]] i j := by
  rw [torusPoint_val, torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp only [cocharacterPoint, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
      AddMonoidAlgebra.lift_single, MonoidHom.coe_comp, AddMonoidHom.coe_toMultiplicative,
      LinearMap.toAddMonoidHom_coe, Function.comp_apply, toAdd_ofAdd, Module.Dual.eval_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, ofAdd_zero, zpowersHom_apply, toAdd_one, zpow_ofNat,
      pow_one, pow_zero, Units.val_one, Units.coeHom_apply, one_smul]

/-- Non-instance: `w ∉ P(λ)(k)` for `λ(t) = diag(t, 1)`: `λ(t) w λ(t)⁻¹` has the entry `t⁻¹`, which
has no limit at `t = 0` (so `P(λ)` is the upper triangular Borel, a proper parabolic).
Catalogue: rt-def-irreducible-local-system-3. -/
theorem weylPoint_not_mem_dynamicParabolic [Nontrivial k] :
    weylPoint ∉ dynamicParabolic (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) c10
      (CommAlgCat.of k k) := by
  rintro ⟨q, hq⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hq
  set l := torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
    (cocharacterPoint c10 (LaurentPolynomial.isUnit_T (R := k) 1).unit)
  have hq' := congrArg
    (fun p : Points k (GL2 k) (LaurentPolynomial k) => (p * l).val.ofConv (x 1 0)) hq
  simp only [inv_mul_cancel_right] at hq'
  rw [mul_val, mul_val] at hq'
  simp only [Fin.sum_univ_two, lam_val, l, pointsMap_val, weylPoint, ofAlgHom_val, liftGL2_x,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_mul,
    zero_add, one_mul, map_one, IsUnit.unit_spec] at hq'
  have h1 : Polynomial.toLaurent (q.val.ofConv (x 1 0) * Polynomial.X) =
      Polynomial.toLaurent (1 : Polynomial k) := by
    rw [map_mul, Polynomial.toLaurent_X, map_one]
    exact hq'
  have h2 := Polynomial.toLaurent_injective h1
  exact Polynomial.not_isUnit_X ⟨⟨_, _, (mul_comm _ _).trans h2, h2⟩, rfl⟩

/-- Characterisation: for `GL₂` and `c = (1, 0)` the dynamic parabolic is proper.
Catalogue: rt-def-irreducible-local-system-3. -/
theorem dynamicParabolic_gl2_ne_top [IsDomain k] :
    dynamicParabolic ((gl2Split (k := k)).torus : GL2 k →ₐ[k] AddMonoidAlgebra k XG) c10
      (CommAlgCat.of k k) ≠ ⊤ := fun h =>
  weylPoint_not_mem_dynamicParabolic (h ▸ Subgroup.mem_top _)

/-- The point prestack `S ↦ pt`. -/
abbrev pointPrestack : CommAlgCat.{0} k ⥤ Type := (Functor.const _).obj PUnit

/-- The trivial `GL₂`-local system over the point reduces to the Borel `P(λ)`, `λ = diag(t, 1)`. -/
theorem reducesTo_borel_trivialTorsor :
    (trivialTorsor (convPointsFunctor k (GL2 k)) pointPrestack
      isFpqcSheaf_convPointsFunctor).ReducesTo
      (dynamicParabolic (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) c10) :=
  reducesTo_dynamicParabolic_trivialTorsor _ _

/-- Test (concrete): the trivial `GL₂`-local system, reducible to the Borel, is not
irreducible (the reduction and the properness of the Borel are both proved, not assumed).
Catalogue: rt-def-irreducible-local-system-3. -/
theorem not_isIrreducible_trivialTorsor_gl2 [IsDomain k] :
    ¬ (trivialTorsor (convPointsFunctor k (GL2 k)) pointPrestack
      isFpqcSheaf_convPointsFunctor).IsIrreducible (gl2Split (k := k)) :=
  fun hσ => hσ c10 ⟨_, dynamicParabolic_gl2_ne_top⟩ reducesTo_borel_trivialTorsor

end GL2

section Torus

variable {k : Type} [CommRing k]

/-- The points of the torus `Spec k[ℤ]` commute (`k[ℤ]` is cocommutative). -/
lemma torusPoints_comm {S : Type} [CommRing S] [Algebra k S]
    (p q : Points k (AddMonoidAlgebra k ℤ) S) : p * q = q * p :=
  Units.ext (mul_comm (p : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] S)) q)

/-- Degenerate: for the torus `G = 𝔾_m` every dynamic parabolic is all of `G`.
Catalogue: rt-def-irreducible-local-system-3. -/
theorem dynamicParabolic_torus_eq_top {X : Type} [AddCommGroup X]
    (t : AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra k X) (c : X →ₗ[ℤ] ℤ)
    (S : CommAlgCat.{0} k) : dynamicParabolic t c S = ⊤ := by
  refine eq_top_iff.2 fun g _ => ⟨pointsMap k _ (IsScalarTower.toAlgHom k S (Polynomial S)) g, ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [torusPoints_comm _ (pointsMap k _ _ g), mul_inv_cancel_right]
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
    (Polynomial.toLaurent_C _).trans (LaurentPolynomial.C_eq_algebraMap _)))

/-- Degenerate (torus): every `𝔾_m`-local system is irreducible (its only parabolic is `𝔾_m`).
Catalogue: rt-def-irreducible-local-system-3. -/
theorem isIrreducible_splitTorus {Y : CommAlgCat.{0} k ⥤ Type}
    (σ : PrestackTorsor (convPointsFunctor k (AddMonoidAlgebra k ℤ)) Y) :
    σ.IsIrreducible (splitTorus k) :=
  fun c ⟨S, hS⟩ _ => hS (dynamicParabolic_torus_eq_top _ c S)

/-- Characterisation: every local system reduces to `G` itself (so only proper parabolics count).
Catalogue: rt-def-irreducible-local-system-3. -/
theorem reducesTo_top {G : CommAlgCat.{0} k ⥤ GrpCat.{0}} {Y : CommAlgCat.{0} k ⥤ Type}
    (σ : PrestackTorsor G Y) : σ.ReducesTo fun _ => ⊤ :=
  ⟨fun _ => Set.univ, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun S p p' _ _ h => (σ.existsUnique_act S p p' h).exists.elim fun g hg =>
      ⟨g, Subgroup.mem_top g, hg⟩,
    fun S y => (σ.locallyTrivial S y).elim fun T ⟨f, hf, p, hp⟩ => ⟨T, f, hf, p, trivial, hp⟩⟩

/-- A local system with a reduction to a proper parabolic `P(λ)` (e.g. a Borel) is not
irreducible.
Catalogue: rt-def-irreducible-local-system-3. -/
theorem not_isIrreducible_of_reducesTo {H ι X Y' : Type} [CommRing H] [HopfAlgebra k H] [Finite ι]
    [AddCommGroup X] [AddCommGroup Y'] [Module.Finite ℤ X] [Module.Finite ℤ Y']
    (Gv : SplitReductiveGroup k H ι X Y') {Y : CommAlgCat.{0} k ⥤ Type}
    (σ : PrestackTorsor (convPointsFunctor k H) Y) (c : X →ₗ[ℤ] ℤ) (S : CommAlgCat.{0} k)
    (hS : dynamicParabolic (Gv.torus : H →ₐ[k] _) c S ≠ ⊤)
    (h : σ.ReducesTo (dynamicParabolic (Gv.torus : H →ₐ[k] _) c)) : ¬ σ.IsIrreducible Gv :=
  fun hσ => hσ c ⟨S, hS⟩ h

end Torus

section Agreement

/-- Characterisation (reuse): the module's `P(λ)` is the library's `HopfAlgebra.dynamicParabolic`
for the cocharacter `l = λ ∘ torus : H → k[t^±]`.
Catalogue: rt-def-irreducible-local-system-3. -/
theorem dynamicParabolic_eq_library {k : Type} [CommRing k] {H : Type} [CommRing H]
    [HopfAlgebra k H] {X : Type} [AddCommGroup X] (torus : H →ₐ[k] AddMonoidAlgebra k X)
    (c : X →ₗ[ℤ] ℤ) (l : H →ₐc[k] LaurentPolynomial k)
    (hl : (l : H →ₐ[k] LaurentPolynomial k) =
      (AddMonoidAlgebra.lift k (LaurentPolynomial k) X
        (cocharacterPoint c (LaurentPolynomial.isUnit_T 1).unit)).comp torus)
    (S : CommAlgCat.{0} k) :
    AlgebraicGeometry.dynamicParabolic torus c S = HopfAlgebra.dynamicParabolic l S := by
  have key : pointsMap k H (AddMonoidAlgebra.lift k (LaurentPolynomial S) ℤ
      (AddMonoidAlgebra.of S ℤ)) (Points.ofAlgHom k H (l : H →ₐ[k] LaurentPolynomial k)) =
      torusPoint torus (cocharacterPoint c (LaurentPolynomial.isUnit_T (R := S) 1).unit) := by
    refine Units.ext (WithConv.ofConv_injective ?_)
    change (AddMonoidAlgebra.lift k (LaurentPolynomial S) ℤ (AddMonoidAlgebra.of S ℤ)).comp
      (l : H →ₐ[k] LaurentPolynomial k) = (AddMonoidAlgebra.lift k _ X _).comp torus
    rw [hl, ← AlgHom.comp_assoc]
    congr 1
    refine AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)
    simp only [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul, cocharacterPoint,
      MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply]
    have hu : Units.map (AddMonoidAlgebra.lift k (LaurentPolynomial S) ℤ
        (AddMonoidAlgebra.of S ℤ) : LaurentPolynomial k →* LaurentPolynomial S)
        (LaurentPolynomial.isUnit_T 1).unit = (LaurentPolynomial.isUnit_T (R := S) 1).unit :=
      Units.ext (by
        change AddMonoidAlgebra.lift k _ ℤ _ (AddMonoidAlgebra.single 1 1) = _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        rfl)
    rw [← hu, ← map_zpow]
    rfl
  ext g
  change g ∈ Subgroup.comap _ _ ↔ g ∈ Subgroup.comap _ _
  rw [Subgroup.mem_comap, Subgroup.mem_comap]
  unfold conjByCocharacter
  rw [key]

end Agreement

section Geometric

variable {k Γ : Type} [Field k] [Group Γ] (N : Subgroup Γ)

/-- The `IsSimpleModule` form, `ρ|_N` is a simple `k[N]`-module. -/
lemma isGeometricallyIrreducible_iff_isSimpleModule {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Representation k Γ V) : ρ.IsGeometricallyIrreducible N ↔
      IsSimpleModule (MonoidAlgebra k N) (Representation.asModule (ρ.comp N.subtype)) :=
  Representation.irreducible_iff_isSimpleModule_asModule _

/-- Degenerate: the zero representation is not geometrically irreducible.
Catalogue: rt-def-geometrically-irreducible-local-system. -/
theorem not_isGeometricallyIrreducible_zero :
    ¬ (Representation.trivial k Γ PUnit.{1}).IsGeometricallyIrreducible N := fun h => by
  have := (isGeometricallyIrreducible_iff_isSimpleModule N _).1 h
  obtain ⟨a, b, hab⟩ := (IsSimpleModule.nontrivial (MonoidAlgebra k N)
    (Representation.asModule
      ((Representation.trivial k Γ PUnit.{1}).comp N.subtype))).exists_pair_ne
  exact hab (Subsingleton.elim (α := PUnit.{1}) a b)

/-- Characterisation: a one-dimensional representation (here the trivial one) is geometrically
irreducible for every `N`.
Catalogue: rt-def-geometrically-irreducible-local-system. -/
theorem isGeometricallyIrreducible_trivial :
    (Representation.trivial k Γ k).IsGeometricallyIrreducible N := by
  rw [isGeometricallyIrreducible_iff_isSimpleModule]
  set ρ := (Representation.trivial k Γ k).comp N.subtype
  have key : ∀ (t : k) (x : Representation.asModule ρ), MonoidAlgebra.single (1 : N) t • x =
      (show Representation.asModule ρ from t * (show k from x)) := fun t x => by
    rw [Representation.single_smul]; rfl
  refine (isSimpleModule_iff _ _).2
    { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := ?_ }
  · have : (show Representation.asModule ρ from (1 : k)) ∈
        (⊥ : Submodule (MonoidAlgebra k N) (Representation.asModule ρ)) :=
      h ▸ Submodule.mem_top
    have h0 := (Submodule.mem_bot (MonoidAlgebra k N)).1 this
    exact one_ne_zero (α := k) h0
  · intro W
    by_cases hW : ∀ x ∈ W, x = 0
    · exact Or.inl ((Submodule.eq_bot_iff W).2 hW)
    · simp only [not_forall] at hW
      obtain ⟨x, hx, hx0⟩ := hW
      refine Or.inr (eq_top_iff.2 fun y _ => ?_)
      have hy : MonoidAlgebra.single (1 : N) ((show k from y) * (show k from x)⁻¹) • x = y := by
        rw [key]; exact inv_mul_cancel_right₀ hx0 (show k from y)
      exact hy ▸ W.smul_mem _ hx

/-- Non-instance (`N`-sensitive): for `N = ⊥` no representation on `k²` is geometrically
irreducible, whatever `ρ` does on `Γ` (`ρ|_⊥` is trivial and fixes the line `k × 0`).
Catalogue: rt-def-geometrically-irreducible-local-system. -/
theorem not_isGeometricallyIrreducible_bot_prod (ρ : Representation k Γ (k × k)) :
    ¬ ρ.IsGeometricallyIrreducible ⊥ := by
  intro h
  have hs : IsSimpleOrder (Subrepresentation (ρ.comp (⊥ : Subgroup Γ).subtype)) := h
  let L : Subrepresentation (ρ.comp (⊥ : Subgroup Γ).subtype) :=
    ⟨LinearMap.ker (LinearMap.snd k k k), fun g v hv => by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.mem_bot.1 g.2, map_one]
      exact hv⟩
  rcases hs.eq_bot_or_eq_top L with hL | hL
  · have h1 : ((1 : k), (0 : k)) ∈ L.toSubmodule := LinearMap.mem_ker.2 rfl
    rw [congrArg Subrepresentation.toSubmodule hL] at h1
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot k).1 h1))
  · have h2 : ((0 : k), (1 : k)) ∈ L.toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule hL]
      exact Submodule.mem_top
    exact one_ne_zero (LinearMap.mem_ker.1 h2)

end Geometric

section Inhabitants

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (Y : CommAlgCat.{u} k ⥤ Type u) (hG : IsFpqcSheaf G)

variable {G Y hG}

/-- The constant point `γ_S ∈ G(S)` of a `k`-point `γ ∈ G(k)`, `S` a `k`-algebra. -/
def constPoint (γ : G.obj (CommAlgCat.of k k)) (S : CommAlgCat.{u} k) : G.obj S :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId k S))).hom γ

lemma map_constPoint (γ : G.obj (CommAlgCat.of k k)) {S T : CommAlgCat.{u} k} (f : S ⟶ T) :
    (G.map f).hom (constPoint γ S) = constPoint γ T := by
  unfold constPoint
  rw [← GrpCat.comp_apply, ← G.map_comp]
  congr 3
  exact CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- The gauge transformation `(g, y) ↦ (g γ, y)` of the trivial torsor by a constant point
`γ ∈ G(k)`, acting on the right (so it commutes with the left `G`-action).
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
def gaugeHom (γ : G.obj (CommAlgCat.of k k)) :
    (trivialTorsor G Y hG).Hom (trivialTorsor G Y hG) where
  app := { app S := TypeCat.ofHom fun p => (p.1 * constPoint γ S, p.2)
           naturality S T f := by
             ext p
             refine Prod.ext ?_ rfl
             change (G.map f).hom p.1 * constPoint γ T = (G.map f).hom (p.1 * constPoint γ S)
             rw [map_mul, map_constPoint] }
  app_proj := rfl
  app_act S g p := Prod.ext (mul_assoc g p.1 (constPoint γ S)) rfl

/-- The affine line `𝔸¹_ℂ = Spec ℂ[x]` as a prestack, `S ↦ Hom(ℂ[x], S)`. -/
abbrev affineLine : CommAlgCat.{0} ℂ ⥤ Type :=
  coyoneda.obj (Opposite.op (CommAlgCat.of ℂ (Polynomial ℂ)))

/-- The trivial rank-one local system `(𝒪, d)` on `𝔸¹_ℂ` relative to `R = ℂ`: the trivial
`𝔾_m`-torsor over the de Rham prestack `S ↦ 𝔸¹(S_red) × Hom(ℂ, S)`, a point of `Loc_1(𝔸¹)(ℂ)`.
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
def trivialLocalSystemAffineLine :
    PrestackTorsor (multGroup ℂ)
      (relativePrestack reductionFunctor affineLine (CommAlgCat.of ℂ ℂ)) :=
  trivialTorsor _ _ isFpqcSheaf_convPointsFunctor

/-- The point `-1 ∈ ℂˣ = 𝔾_m(ℂ)`: the `ℂ`-algebra map `ℂ[ℤ] → ℂ`, `[n] ↦ (-1)ⁿ`. -/
def negOnePoint : (multGroup ℂ).obj (CommAlgCat.of ℂ ℂ) :=
  Points.ofAlgHom ℂ (AddMonoidAlgebra ℂ ℤ)
    (AddMonoidAlgebra.lift ℂ ℂ ℤ ((Units.coeHom ℂ).comp (zpowersHom ℂˣ (-1))))

/-- The gauge automorphism of the trivial local system over `𝔸¹_ℂ` by the constant
`-1 ∈ ℂˣ` (an automorphism of `(𝒪, d)`, the generator of its sign gauges `μ₂ ⊂ ℂˣ`).
See more: beilinson-drinfeld-hitchin, p. 56, prose (§2.11, §2.11.1).
Catalogue: rt-def-moduli-stack-g-local-systems. -/
def negOneGaugeAffineLine :
    PrestackTorsor.Hom trivialLocalSystemAffineLine trivialLocalSystemAffineLine :=
  gaugeHom negOnePoint

end Inhabitants

end LocalSystemModuliSanity
