import Canon.LanglandsStatement.RootedGlobalChain
import Canon.Lemmas.LanglandsStatement.GlobalCutFixtures

/-!
# Tests of chains with square roots of a line at the cuts

Every point of the gerbe gives a chain with roots, with that root at every cut, so the trivial
bundle and the trivial line give one over every tuple; a line at a cut of such a chain is a square;
and negation of the roots lies over the identity of the chain.
-/

noncomputable section

namespace LanglandsStatement.RootedGlobalChain.Sanity

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands GlobalCutFixtures
open scoped TensorProduct

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

/-- The line at a bundle, over the algebra of the bundle. -/
abbrev lineAt (L : StackLine (bunStack X G)) (R : CommAlgCat.{u} k)
    (P : SchemeTorsor G (X ⊗ testScheme R)) : ModuleCat.{u} R :=
  L.module (⟨R, P⟩ : BunPoint X G)

omit [IsProper X.hom] in
/-- A root moves along a map of bundles over the identity of the algebra. -/
theorem exists_root_over {R : CommAlgCat.{u} k} {P P' : SchemeTorsor G (X ⊗ testScheme R)}
    (φ : (⟨R, P⟩ : BunPoint X G) ⟶ ⟨R, P'⟩) (hφ : φ.map = 𝟙 R) (M : ModuleCat.{u} R)
    (q : M →ₗ[R] M →ₗ[R] lineAt L R P)
    (hq : Function.Surjective (TensorProduct.lift q)) :
    ∃ q' : M →ₗ[R] M →ₗ[R] lineAt L R P',
      Function.Surjective (TensorProduct.lift q') ∧ ∀ x y, L.map φ (q x y) = q' x y := by
  let l : lineAt L R P →ₗ[R] lineAt L R P' :=
    { toFun := L.map φ
      map_add' := (L.map φ).map_add
      map_smul' := fun r x => (L.map_smul φ r x).trans
        (congrArg (fun f : R ⟶ R => f.hom r • (show lineAt L R P' from L.map φ x)) hφ) }
  refine ⟨q.compr₂ l, fun y => ?_, fun _ _ => rfl⟩
  have hl : LinearMap.range (l ∘ₗ TensorProduct.lift q) = ⊤ := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hq, Submodule.map_top]
    refine top_unique ((L.span_range_map φ).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  obtain ⟨t, ht⟩ := LinearMap.range_eq_top.1 hl y
  exact ⟨t, by rw [TensorProduct.lift_compr₂]; exact ht⟩

/-- A point of the gerbe gives a chain with roots over each tuple, with that root at every cut. -/
theorem exists_rooted (P : SquareRootPoint L) (ρ : ModuleOperation.{w})
    (x : Fin ρ.tgt.size → (testScheme P.point.algebra ⟶ X)) :
    ∃ A : RootedGlobalChain.{u, w} L, (toOperation L).obj A = ρ ∧
      ∀ c, ∃ f : P ⟶ A.rootPoint c, IsIso (BunPoint.Hom.map f.point) := by
  obtain ⟨⟨R, T⟩, M₀, hM, q, hq⟩ := P
  let M : ModuleCat.{u} R := M₀
  obtain ⟨t, r, h₁, h₂, ht⟩ := exists_constant x T
  let C : GlobalChain.{u, w} X G := ⟨ρ, R, x, t, r, h₁, h₂⟩
  have key : ∀ c : GlobalCut ρ, ∃ (φ : (⟨R, T⟩ : BunPoint X G) ⟶
        ⟨R, (t c.1).pullback (c.1.wholeCurve x c.2)⟩)
      (q' : M →ₗ[R] M →ₗ[R] lineAt L R ((t c.1).pullback (c.1.wholeCurve x c.2))),
      φ.map = 𝟙 R ∧ Function.Surjective (TensorProduct.lift q') ∧
        ∀ a b, L.map φ (q a b) = q' a b := fun c => by
    obtain ⟨m⟩ := ht c.1
    let φ : (⟨R, T⟩ : BunPoint X G) ⟶ ⟨R, (t c.1).pullback (c.1.wholeCurve x c.2)⟩ :=
      ⟨𝟙 R, (SchemeTorsor.MapOver.ofPullback _ _).compOver m (by
        rw [GlobalNode.wholeCurve_ι]
        simp)⟩
    obtain ⟨q', hq', he⟩ := exists_root_over φ rfl M q hq
    exact ⟨φ, q', rfl, hq', he⟩
  choose φ q' hφ hq' he using key
  refine ⟨⟨C, fun _ => M, fun _ => hM, q', hq'⟩, rfl, fun c => ⟨⟨φ c, AddMonoidHom.id _,
    fun r a => ?_, ?_, he c⟩, ?_⟩⟩
  · exact (congrArg (fun f : R ⟶ R => f.hom r • (show M from a)) (hφ c)).symm
  · exact top_unique fun a _ => Submodule.subset_span ⟨a, rfl⟩
  · change IsIso (φ c).map
    rw [hφ]
    exact IsIso.id R

/-- The trivial bundle and the trivial line give a chain with roots over every tuple. -/
theorem exists_trivial [Flat G.hom] [LocallyOfFinitePresentation G.hom] (ρ : ModuleOperation.{w})
    (R : CommAlgCat.{u} k) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    ∃ A : RootedGlobalChain.{u, w} (StackLine.trivial (bunStack X G)),
      (toOperation _).obj A = ρ :=
  let P : SquareRootPoint (StackLine.trivial (bunStack X G)) :=
    ⟨⟨R, SchemeTorsor.trivial G _⟩, ModuleCat.of R R, inferInstanceAs (Module.Invertible R R),
      LinearMap.mul R R, fun y => ⟨(1 : R) ⊗ₜ[R] y, one_mul (M := R) y⟩⟩
  (exists_rooted P ρ x).imp fun _ h => h.1

/-- The square of the root at a cut is the line there, so a line that is no square has none. -/
theorem square_root_cut (A : RootedGlobalChain.{u, w} L) (c : GlobalCut A.chain.operation) :
    Nonempty ((A.root c ⊗[(bunStack X G).p.obj (A.chain.cutBundle c.1 c.2)] A.root c) ≃ₗ[
      (bunStack X G).p.obj (A.chain.cutBundle c.1 c.2)]
        L.module (A.chain.cutBundle c.1 c.2)) :=
  have := A.invertible c
  have := L.invertible (A.chain.cutBundle c.1 c.2)
  ⟨LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective (A.square_surjective c))⟩

/-- The chain of roots with each root negated, as an endomorphism. -/
def negEnd (A : RootedGlobalChain.{u, w} L) : A ⟶ A where
  chain := GlobalChain.Hom.id A.chain
  root {D _} h := (gerbeNeg L).hom.app (A.rootPoint D) ≫ castPoint (eq_of_eq_lift_id h)
  root_point {D _} h := by
    refine (SquareRootPoint.comp_point _ _).trans ?_
    rw [castPoint_point (eq_of_eq_lift_id h) (congrArg Subtype.val h).le]
    exact Category.id_comp _

/-- Negation of the roots forgets to the identity of the chain. -/
theorem toChain_negEnd (A : RootedGlobalChain.{u, w} L) :
    (toChain L).map (negEnd A) = 𝟙 A.chain :=
  rfl

/-- It is not the identity where two is a unit and the root at some cut is not zero. -/
theorem negEnd_ne_id (A : RootedGlobalChain.{u, w} L) (c : GlobalCut A.chain.operation)
    (h2 : IsUnit (2 : (bunStack X G).p.obj (A.chain.cutBundle c.1 c.2)))
    [Nontrivial (A.root c)] : negEnd A ≠ 𝟙 A := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A.root c)
  have e : c = c.lift (GlobalChain.Hom.id A.chain).operation :=
    Subtype.ext c.1.lift_id.symm
  have h' : ∀ (f g : A ⟶ A) (hfg : f = g) (hf : c = c.lift f.chain.operation)
      (hg : c = c.lift g.chain.operation), (f.root hf).root x = (g.root hg).root x := by
    rintro f g rfl _ _
    rfl
  have h'' : -x = x := h' _ _ h e e
  refine hx (h2.smul_eq_zero.1 ?_)
  rw [two_smul]
  nth_rewrite 1 [← h'']
  exact neg_add_cancel x

/-- Composition with the negation twice gives back the identity of the chain. -/
theorem toChain_negEnd_sq (A : RootedGlobalChain.{u, w} L) :
    (toChain L).map (negEnd A ≫ negEnd A) = 𝟙 A.chain := by
  rw [Functor.map_comp, toChain_negEnd]
  exact Category.id_comp _

/-- Roots are a structure and no property: where two is a unit some chain with roots of the
trivial line has an endomorphism over the identity of its chain other than the identity. -/
theorem exists_end_over_id [Nontrivial k] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (h2 : IsUnit (2 : k)) :
    ∃ (A : RootedGlobalChain.{u, w} (StackLine.trivial (bunStack X G))) (f : A ⟶ A),
      (toChain _).map f = 𝟙 A.chain ∧ f ≠ 𝟙 A := by
  let R : CommAlgCat.{u} k := CommAlgCat.of k k
  let P : SquareRootPoint (StackLine.trivial (bunStack X G)) :=
    ⟨⟨R, SchemeTorsor.trivial G _⟩, ModuleCat.of R R, inferInstanceAs (Module.Invertible R R),
      LinearMap.mul R R, fun y => ⟨(1 : R) ⊗ₜ[R] y, one_mul (M := R) y⟩⟩
  obtain ⟨A, -, hA⟩ := exists_rooted P (still.{w}) (fun i => Fin.elim0 i)
  let c : GlobalCut A.chain.operation := ⟨before _, rfl⟩
  obtain ⟨f, hf⟩ := hA c
  let φ : (bunStack X G).p.obj (A.chain.cutBundle c.1 c.2) →ₐ[k] k :=
    (inv (BunPoint.Hom.map f.point)).hom
  have : Nontrivial ((bunStack X G).p.obj (A.chain.cutBundle c.1 c.2)) :=
    φ.toRingHom.domain_nontrivial
  have : Nontrivial (A.root c) := not_subsingleton_iff_nontrivial.1 fun _ => by
    let one : (bunStack X G).p.obj (A.chain.cutBundle c.1 c.2) := 1
    obtain ⟨t, ht⟩ := A.square_surjective c one
    have : t = 0 := by
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [this, map_zero] at ht
    exact zero_ne_one (α := (bunStack X G).p.obj (A.chain.cutBundle c.1 c.2)) ht
  refine ⟨A, negEnd A, toChain_negEnd A, negEnd_ne_id A c ?_⟩
  have h := h2.map (algebraMap k ((bunStack X G).p.obj (A.chain.cutBundle c.1 c.2)))
  rwa [map_ofNat] at h

/-- An endomorphism over the identity of a chain fixes every bundle: it only moves the roots. -/
theorem end_over_id_point (A : RootedGlobalChain.{u, w} L) (f : A ⟶ A)
    (hf : (toChain L).map f = 𝟙 A.chain) {c : GlobalCut A.chain.operation}
    (h : c = c.lift f.chain.operation) : (f.root h).point = 𝟙 (A.rootPoint c).point := by
  obtain ⟨φ, r, hp⟩ := f
  obtain rfl : φ = GlobalChain.Hom.id A.chain := hf
  exact (hp h).trans (GlobalChain.cutMap_id c _)

/-- The roots at two cuts move independently: one can be negated and the other kept. -/
theorem exists_end_neg_one_cut (A : RootedGlobalChain.{u, w} L)
    (c d : GlobalCut A.chain.operation) (hcd : c ≠ d) :
    ∃ f : A ⟶ A, (toChain L).map f = 𝟙 A.chain ∧
      (∀ (h : c = c.lift f.chain.operation) (x : A.root c), (f.root h).root x = -x) ∧
      ∀ (h : d = d.lift f.chain.operation) (x : A.root d), (f.root h).root x = x := by
  have key : ∀ D : GlobalCut A.chain.operation, ∃ s : A.rootPoint D ⟶ A.rootPoint D,
      s.point = 𝟙 (A.rootPoint D).point ∧
        (D = c → s = (gerbeNeg L).hom.app (A.rootPoint D)) ∧ (D = d → s = 𝟙 _) := fun D => by
    by_cases hD : D = c
    · exact ⟨_, rfl, fun _ => rfl, fun h => absurd (hD.symm.trans h) hcd⟩
    · exact ⟨𝟙 _, SquareRootPoint.id_point _, fun h => absurd h hD, fun _ => rfl⟩
  choose σ hσ hc hd using key
  refine ⟨⟨GlobalChain.Hom.id A.chain, fun {D _} h => σ D ≫ castPoint (eq_of_eq_lift_id h),
    fun {D _} h => ?_⟩, rfl, fun h x => ?_, fun h x => ?_⟩
  · refine (SquareRootPoint.comp_point _ _).trans ?_
    rw [hσ, castPoint_point (eq_of_eq_lift_id h) (congrArg Subtype.val h).le]
    exact Category.id_comp _
  · change (σ c).root x = -x
    rw [hc c rfl]
    rfl
  · change (σ d).root x = x
    rw [hd d rfl]
    rfl

/-- The Hecke stack with roots has a root at each of its two bundles: over one acting colour some
chain has two cuts whose roots move independently. -/
theorem exists_oneStep_signs [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (R : CommAlgCat.{u} k) (x : Fin oneStep.{w}.tgt.size → (testScheme R ⟶ X)) :
    ∃ (A : RootedGlobalChain.{u, w} (StackLine.trivial (bunStack X G)))
      (c d : GlobalCut A.chain.operation) (f : A ⟶ A),
      c ≠ d ∧ (toChain _).map f = 𝟙 A.chain ∧
        (∀ (h : c = c.lift f.chain.operation) (y : A.root c), (f.root h).root y = -y) ∧
        ∀ (h : d = d.lift f.chain.operation) (y : A.root d), (f.root h).root y = y := by
  obtain ⟨A, hA⟩ := exists_trivial (G := G) oneStep.{w} R x
  have hne : before A.chain.operation ≠ after A.chain.operation := by
    have h : A.chain.operation = oneStep.{w} := hA
    rw [h]
    exact before_ne_after
  let c : GlobalCut A.chain.operation := ⟨before _, rfl⟩
  let d : GlobalCut A.chain.operation := ⟨after _, rfl⟩
  have hcd : c ≠ d := fun h => hne (congrArg Subtype.val h)
  obtain ⟨f, h₁, h₂, h₃⟩ := exists_end_neg_one_cut A c d hcd
  exact ⟨A, c, d, f, hcd, h₁, h₂, h₃⟩

/-- Over the identity of the chain the automorphisms of a trivialised root are of square one. -/
theorem end_root_sq_eq_one (A : RootedGlobalChain.{u, w} (StackLine.trivial (bunStack X G)))
    (f : A ⟶ A) (hf : (toChain _).map f = 𝟙 A.chain) {c : GlobalCut A.chain.operation}
    (h : c = c.lift f.chain.operation) (e : A.root c)
    (he : A.square c e e = (1 : (bunStack X G).p.obj (A.chain.cutBundle c.1 c.2))) :
    A.square c ((f.root h).root e) ((f.root h).root e) =
      (1 : (bunStack X G).p.obj (A.chain.cutBundle c.1 c.2)) := by
  have hs := (f.root h).map_square e e
  rw [end_over_id_point A f hf h, (StackLine.trivial (bunStack X G)).map_id] at hs
  exact hs.symm.trans he

end LanglandsStatement.RootedGlobalChain.Sanity

end
