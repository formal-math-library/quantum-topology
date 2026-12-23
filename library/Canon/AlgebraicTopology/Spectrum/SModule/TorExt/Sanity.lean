import Canon.AlgebraicTopology.Spectrum.SModule.TorExt
import Canon.AlgebraicTopology.Spectrum.SModule.CellModule.Sanity

universe u v

open CategoryTheory Limits Opposite Module

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

namespace Spectrum

variable {A : IndexingSet U}

/-- `πₙ(𝟙) = 1`. -/
theorem homotopyGroupMap_id_apply' (X : Spectrum.{u, v} A) (n : ℤ) (V : A)
    (h : 0 ≤ n + finrank ℝ V.1) (x : X.homotopyGroup n V h) :
    homotopyGroupMap (𝟙 X) n V h x = x := by
  induction x using Quotient.inductionOn' with
  | h p => rfl

/-- `πₙ(g ∘ f) = πₙ(g) ∘ πₙ(f)`. -/
theorem homotopyGroupMap_comp_apply {X Y Z : Spectrum.{u, v} A} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ)
    (V : A) (h : 0 ≤ n + finrank ℝ V.1) (x : X.homotopyGroup n V h) :
    homotopyGroupMap (f ≫ g) n V h x = homotopyGroupMap g n V h (homotopyGroupMap f n V h x) := by
  induction x using Quotient.inductionOn' with
  | h p => rfl

/-- An isomorphism of spectra is a bijection on `πₙ`. -/
def homotopyGroupEquivOfIso {X Y : Spectrum.{u, v} A} (e : X ≅ Y) (n : ℤ) (V : A)
    (h : 0 ≤ n + finrank ℝ V.1) : X.homotopyGroup n V h ≃ Y.homotopyGroup n V h where
  toFun := homotopyGroupMap e.hom n V h
  invFun := homotopyGroupMap e.inv n V h
  left_inv x := by rw [← homotopyGroupMap_comp_apply, e.hom_inv_id, homotopyGroupMap_id_apply']
  right_inv x := by rw [← homotopyGroupMap_comp_apply, e.inv_hom_id, homotopyGroupMap_id_apply']

/-- A weak equivalence is a bijection on `πₙ` at the basepoint. -/
theorem bijective_homotopyGroupMap {X Y : Spectrum.{u, v} A} (f : X ⟶ Y)
    (hf : IsWeakEquivalence f) (n : ℤ) (V : A) (h : 0 ≤ n + finrank ℝ V.1) :
    Function.Bijective (homotopyGroupMap f n V h) := by
  have key : ∀ (y : Y.obj.space V) (hxy : f.hom.map V (X.obj.base V) = y),
      Function.Bijective (Prespectrum.Hom.mapHomotopyGroup f.hom V
        (Fin (n + finrank ℝ V.1).toNat) (X.obj.base V) y hxy) := by
    rintro y rfl
    exact hf V _ _
  exact key _ (f.hom.map_base V)

end Spectrum

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure

/-- The adjoint of the composition is `ev ∘ (1 ∧ ev) ∘ α`. -/
theorem functionComp_counit' (M N P : 𝕃.Algebra) :
    (L.smash.map (L.functionComp M N P)).app M ≫ (L.adj M).counit.app P =
      (L.assoc _ _ M).hom ≫ (L.smash.obj _).map ((L.adj M).counit.app N) ≫
        (L.adj N).counit.app P :=
  ((L.adj M).homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)

/-- The adjoint of the identity `S → F_𝕃(M, M)` is `λ`. -/
theorem functionId_counit' (M : 𝕃.Algebra) :
    (L.smash.map (L.functionId M)).app M ≫ (L.adj M).counit.app M = L.unitMap.app M :=
  ((L.adj M).homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)

/-- The shuffle `X ∧ (P ∧ Q) → P ∧ (X ∧ Q)` is natural in `X` (the upstream lemma in
`SModule.Algebra` is private). -/
theorem shuffle_naturality_left' {X X' : 𝕃.Algebra} (g : X ⟶ X') (P Q : 𝕃.Algebra) :
    (L.smash.map g).app ((L.smash.obj P).obj Q) ≫ L.shuffle X' P Q =
      L.shuffle X P Q ≫ (L.smash.obj P).map ((L.smash.map g).app Q) := by
  have h1 : (L.smash.map g).app ((L.smash.obj P).obj Q) ≫ (L.assoc X' P Q).inv =
      (L.assoc X P Q).inv ≫ (L.smash.map ((L.smash.map g).app P)).app Q := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]
  have h2 : (L.smash.map ((L.smash.map g).app P)).app Q ≫ (L.smash.map (L.braid X' P).hom).app Q =
      (L.smash.map (L.braid X P).hom).app Q ≫ (L.smash.map ((L.smash.obj P).map g)).app Q := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, L.braid_naturality_left, Functor.map_comp,
      NatTrans.comp_app]
  simp only [LSmashStructure.shuffle, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, L.assoc_naturality_middle]

namespace SAlgebra

/-- Weak equivalences of `R`-modules compose. -/
theorem weakEquivalences_comp {R : L.SAlgebra} {M M' M'' : R.Mod} (f : M ⟶ M') (g : M' ⟶ M'')
    (hf : Mod.weakEquivalences R f) (hg : Mod.weakEquivalences R g) :
    Mod.weakEquivalences R (f ≫ g) := by
  intro V k x
  have hc := (hg V k (f.hom.hom.f.hom.map V x)).comp (hf V k x)
  refine Eq.subst (motive := fun φ => Function.Bijective φ) ?_ hc
  funext p
  induction p using Quotient.inductionOn' with
  | h p => rfl

/-- `R ∧_R M ≅ M`, `R` a right `R`-module along `1_R`. -/
theorem relSmash_self_iso [HasCoequalizers 𝕃.Algebra] (R : L.SAlgebra) (M : R.Mod) :
    Nonempty (relSmash (rightModOfHom (𝟙 R.carrier.obj) (Category.comp_id _)
      (by simp only [Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp])) M ≅ M.obj.carrier) := by
  have hM : IsIso (L.unitMap.app M.obj.carrier) := M.property
  have hR : IsIso (L.unitMap.app R.carrier.obj) := R.carrier.property
  have hRM : IsIso (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) := by
    rw [(Iso.eq_inv_comp _).2 (L.unitMap_assoc R.carrier.obj M.obj.carrier)]; infer_instance
  let f₁ := (L.smash.map ((L.smash.obj R.carrier.obj).map (𝟙 R.carrier.obj) ≫ R.mul)).app
    M.obj.carrier
  let f₂ := (L.assoc R.carrier.obj R.carrier.obj M.obj.carrier).hom ≫
    (L.smash.obj R.carrier.obj).map M.obj.act
  have h1 : f₁ = (L.smash.map R.mul).app M.obj.carrier := by
    simp only [f₁, CategoryTheory.Functor.map_id, Category.id_comp]
  let s : M.obj.carrier ⟶ (L.smash.obj R.carrier.obj).obj M.obj.carrier :=
    inv (L.unitMap.app M.obj.carrier) ≫ (L.smash.map R.unit).app M.obj.carrier
  let t : (L.smash.obj R.carrier.obj).obj M.obj.carrier ⟶
      (L.smash.obj ((L.smash.obj R.carrier.obj).obj R.carrier.obj)).obj M.obj.carrier :=
    inv (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) ≫
      (L.assoc L.sphere R.carrier.obj M.obj.carrier).inv ≫
        (L.smash.map ((L.smash.map R.unit).app R.carrier.obj)).app M.obj.carrier
  have hs : s ≫ M.obj.act = 𝟙 _ := by
    simp only [s, Category.assoc, M.obj.act_unit, IsIso.inv_hom_id]
  have ht1 : t ≫ f₁ = 𝟙 _ := by
    rw [h1]
    simp only [t, Category.assoc]
    rw [← NatTrans.comp_app, ← Functor.map_comp, R.unit_mul, ← L.unitMap_assoc,
      Iso.inv_hom_id_assoc, IsIso.inv_hom_id]
  have hl : inv (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) ≫
      (L.smash.obj L.sphere).map M.obj.act = M.obj.act ≫ inv (L.unitMap.app M.obj.carrier) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact L.unitMap.naturality M.obj.act
  have ht2 : t ≫ f₂ = M.obj.act ≫ s := by
    simp only [t, s, f₂, Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_left R.unit R.carrier.obj M.obj.carrier),
      Iso.inv_hom_id_assoc, ← (L.smash.map R.unit).naturality, reassoc_of% hl]
  have hc : f₁ ≫ coequalizer.π f₁ f₂ = f₂ ≫ coequalizer.π f₁ f₂ := coequalizer.condition f₁ f₂
  exact ⟨show coequalizer f₁ f₂ ≅ M.obj.carrier from
    { hom := coequalizer.desc M.obj.act (by rw [h1, M.obj.act_assoc, Category.assoc])
      inv := s ≫ coequalizer.π f₁ f₂
      hom_inv_id := coequalizer.hom_ext (by
        rw [coequalizer.π_desc_assoc, Category.comp_id, ← reassoc_of% ht2, ← hc,
          ← Category.assoc, ht1, Category.id_comp])
      inv_hom_id := by rw [Category.assoc, coequalizer.π_desc, hs] }⟩

variable (R : L.SAlgebra) [HasEqualizers 𝕃.Algebra]

/-- Characterisation (EKMM III.6.11): the composition pairing `π` is adjoint to
`ε ∘ (1 ∧ ε) ∘ α`, i.e. `ε ∘ (π ∧ 1) = ε ∘ (1 ∧ ε) ∘ α` on `(F_R(N, P) ∧ F_R(M, N)) ∧ M`. -/
theorem functionSModuleComp_eval (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)
    (M N P : R.Mod) :
    (L.smash.map (R.functionSModuleComp hsymm M N P)).app M.obj.carrier ≫ R.evalSModule M P =
      (L.assoc (R.functionSModule N P) (R.functionSModule M N) M.obj.carrier).hom ≫
        (L.smash.obj (R.functionSModule N P)).map (R.evalSModule M N) ≫ R.evalSModule N P := by
  have hι : R.functionEqComp hsymm M N P ≫ R.functionEqι M P =
      (L.smash.map (R.functionEqι N P)).app (R.functionEq M N) ≫
        (L.smash.obj ((L.function.obj (Opposite.op N.obj.carrier)).obj P.obj.carrier)).map
          (R.functionEqι M N) ≫ L.functionComp _ _ _ := equalizer.lift_ι _ _
  have hc0 : (L.smash.map (R.functionEqComp hsymm M N P ≫ R.functionEqι M P)).app M.obj.carrier ≫
      (L.adj M.obj.carrier).counit.app P.obj.carrier =
        (L.assoc (R.functionEq N P) (R.functionEq M N) M.obj.carrier).hom ≫
          (L.smash.obj (R.functionEq N P)).map ((L.smash.map
            (R.functionEqι M N)).app M.obj.carrier ≫
              (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ (L.smash.map
                (R.functionEqι N P)).app N.obj.carrier ≫
            (L.adj N.obj.carrier).counit.app P.obj.carrier := by
    rw [hι]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, functionComp_counit']
    rw [reassoc_of% (L.assoc_naturality_middle _ (R.functionEqι M N) M.obj.carrier),
      reassoc_of% (L.assoc_naturality_left (R.functionEqι N P) _ M.obj.carrier)]
    dsimp only [Functor.id_obj]
    rw [(L.smash.map (R.functionEqι N P)).naturality_assoc,
      (L.smash.map (R.functionEqι N P)).naturality_assoc]
  have hlam : (L.smash.map (L.unitMap.app (R.functionEq M N))).app M.obj.carrier ≫
      (L.smash.map (R.functionEqι M N)).app M.obj.carrier ≫
        (L.adj M.obj.carrier).counit.app N.obj.carrier =
      (L.assoc L.sphere (R.functionEq M N) M.obj.carrier).hom ≫
        (L.smash.obj L.sphere).map ((L.smash.map (R.functionEqι M N)).app M.obj.carrier ≫
          (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ L.unitMap.app N.obj.carrier := by
    rw [← L.unitMap_assoc, Category.assoc]
    exact congrArg _ (L.unitMap.naturality _).symm
  have hg : (L.smash.map ((L.smash.obj (R.functionEq N P)).map
      (L.unitMap.app (R.functionEq M N)) ≫ R.functionEqComp hsymm M N P)).app M.obj.carrier ≫
        (L.smash.map (R.functionEqι M P)).app M.obj.carrier ≫
          (L.adj M.obj.carrier).counit.app P.obj.carrier =
      (L.assoc (R.functionEq N P) ((L.smash.obj L.sphere).obj (R.functionEq M N))
        M.obj.carrier).hom ≫ (L.smash.obj (R.functionEq N P)).map
          ((L.smash.map (L.unitMap.app (R.functionEq M N))).app M.obj.carrier ≫
            (L.smash.map (R.functionEqι M N)).app M.obj.carrier ≫
              (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫
        (L.smash.map (R.functionEqι N P)).app N.obj.carrier ≫
          (L.adj N.obj.carrier).counit.app P.obj.carrier := by
    have hc1 := hc0
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc] at hc1
    rw [Functor.map_comp L.smash, NatTrans.comp_app, Category.assoc, hc1,
      reassoc_of% (L.assoc_naturality_middle (R.functionEq N P)
        (L.unitMap.app (R.functionEq M N)) M.obj.carrier)]
    simp only [Functor.map_comp, Category.assoc]
  change (L.smash.map ((L.assoc L.sphere (R.functionEq N P)
      ((L.smash.obj L.sphere).obj (R.functionEq M N))).hom ≫ (L.smash.obj L.sphere).map
        ((L.smash.obj (R.functionEq N P)).map (L.unitMap.app (R.functionEq M N)) ≫
          R.functionEqComp hsymm M N P))).app M.obj.carrier ≫
      (L.assoc L.sphere (R.functionEq M P) M.obj.carrier).hom ≫
        (L.smash.obj L.sphere).map ((L.smash.map (R.functionEqι M P)).app M.obj.carrier ≫
          (L.adj M.obj.carrier).counit.app P.obj.carrier) ≫ L.unitMap.app P.obj.carrier =
    (L.assoc ((L.smash.obj L.sphere).obj (R.functionEq N P))
      ((L.smash.obj L.sphere).obj (R.functionEq M N)) M.obj.carrier).hom ≫
      (L.smash.obj ((L.smash.obj L.sphere).obj (R.functionEq N P))).map
        ((L.assoc L.sphere (R.functionEq M N) M.obj.carrier).hom ≫
          (L.smash.obj L.sphere).map ((L.smash.map (R.functionEqι M N)).app M.obj.carrier ≫
            (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ L.unitMap.app N.obj.carrier) ≫
      (L.assoc L.sphere (R.functionEq N P) N.obj.carrier).hom ≫
        (L.smash.obj L.sphere).map ((L.smash.map (R.functionEqι N P)).app N.obj.carrier ≫
          (L.adj N.obj.carrier).counit.app P.obj.carrier) ≫ L.unitMap.app P.obj.carrier
  rw [reassoc_of% (L.assoc_naturality_right L.sphere (R.functionEq N P)
      ((L.assoc L.sphere (R.functionEq M N) M.obj.carrier).hom ≫
        (L.smash.obj L.sphere).map ((L.smash.map (R.functionEqι M N)).app M.obj.carrier ≫
          (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ L.unitMap.app N.obj.carrier)),
    ← hlam, Functor.map_comp L.smash (L.assoc _ _ _).hom, NatTrans.comp_app, Category.assoc,
    reassoc_of% (L.assoc_naturality_middle L.sphere ((L.smash.obj (R.functionEq N P)).map
      (L.unitMap.app (R.functionEq M N)) ≫ R.functionEqComp hsymm M N P) M.obj.carrier),
    ← Functor.map_comp_assoc, hg]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (L.pentagon L.sphere (R.functionEq N P)
    ((L.smash.obj L.sphere).obj (R.functionEq M N)) M.obj.carrier)]

/-- Characterisation (EKMM III.6): the unit `S → F_R(M, M)` evaluates to `λ`,
`ε ∘ (η ∧ 1) = λ_M`. -/
theorem functionSModuleUnit_eval (hS : L.IsSModule L.sphere)
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y)
    (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _) (M : R.Mod) :
    (L.smash.map (R.functionSModuleUnit hS htri hsymm M)).app M.obj.carrier ≫
      R.evalSModule M M = L.unitMap.app M.obj.carrier := by
  have : IsIso (L.unitMap.app L.sphere) := ⟨@IsIso.out _ _ _ _ _ hS⟩
  have hid : (L.smash.map (R.functionEqId htri hsymm M)).app M.obj.carrier ≫
      (L.smash.map (R.functionEqι M M)).app M.obj.carrier ≫
        (L.adj M.obj.carrier).counit.app M.obj.carrier = L.unitMap.app M.obj.carrier := by
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp,
      show R.functionEqId htri hsymm M ≫ R.functionEqι M M = L.functionId M.obj.carrier from
        equalizer.lift_ι _ _, functionId_counit']
  change (L.smash.map (inv (L.unitMap.app L.sphere) ≫
      (L.smash.obj L.sphere).map (R.functionEqId htri hsymm M))).app M.obj.carrier ≫
    (L.assoc L.sphere (R.functionEq M M) M.obj.carrier).hom ≫
      (L.smash.obj L.sphere).map ((L.smash.map (R.functionEqι M M)).app M.obj.carrier ≫
        (L.adj M.obj.carrier).counit.app M.obj.carrier) ≫ L.unitMap.app M.obj.carrier =
    L.unitMap.app M.obj.carrier
  have hn := L.unitMap.naturality (L.unitMap.app M.obj.carrier)
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  rw [Functor.map_comp L.smash (inv _), NatTrans.comp_app, Category.assoc,
    reassoc_of% (L.assoc_naturality_middle L.sphere (R.functionEqId htri hsymm M) M.obj.carrier),
    ← Functor.map_comp_assoc, hid, hn, reassoc_of% (L.unitMap_assoc L.sphere M.obj.carrier),
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]

/-- Characterisation (EKMM III.6.11): `ε` removes the sphere first and then evaluates,
`ε = ev ∘ (ι ∧ 1) ∘ (λ ∧ 1)` on `F_R(M, N) ∧ M = (S ∧ E(M, N)) ∧ M`. -/
theorem evalSModule_eq (M N : R.Mod) :
    R.evalSModule M N =
      (L.smash.map (L.unitMap.app (R.functionEq M N))).app M.obj.carrier ≫
        (L.smash.map (R.functionEqι M N)).app M.obj.carrier ≫
          (L.adj M.obj.carrier).counit.app N.obj.carrier := by
  have hn := L.unitMap.naturality ((L.smash.map (R.functionEqι M N)).app M.obj.carrier ≫
    (L.adj M.obj.carrier).counit.app N.obj.carrier)
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  rw [SAlgebra.evalSModule, hn]
  exact (reassoc_of% (L.unitMap_assoc (R.functionEq M N) M.obj.carrier)) _

omit [HasEqualizers 𝕃.Algebra] in
/-- Test (EKMM IV.1): `Tor_n^R(R, N) ≅ πₙ(N)`, `R` a right `R`-module over itself; the cell
approximation is absorbed by its weak equivalence. -/
theorem Tor_self_equiv [HasCoequalizers 𝕃.Algebra] (N : R.Mod) (Γ : CellApprox R N) (n : ℤ)
    (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) :
    Nonempty (Tor (rightModOfHom (𝟙 R.carrier.obj) (Category.comp_id _)
      (by simp only [Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp])) N Γ n V h ≃ Spectrum.homotopyGroup N.obj.carrier.A n V h) := by
  obtain ⟨e⟩ := relSmash_self_iso R Γ.obj
  exact ⟨(Spectrum.homotopyGroupEquivOfIso (𝕃.forget.mapIso e) n V h).trans
    (Equiv.ofBijective _ (Spectrum.bijective_homotopyGroupMap _ Γ.weq n V h))⟩

/-- A cell approximation of `M` composed with a weak equivalence `M → M'`. -/
def CellApprox.compWeq {M M' : R.Mod} (Γ : CellApprox R M)
    (w : M ⟶ M') (hw : Mod.weakEquivalences R w) : CellApprox R M' :=
  ⟨Γ.obj, Γ.isCell, Γ.hom ≫ w, weakEquivalences_comp _ _ Γ.weq hw⟩

omit [HasEqualizers 𝕃.Algebra] in
/-- Characterisation (derived functor): `Tor_n^R(M, −)` is invariant under a weak equivalence
`N → N'` (it sees `N` only through its cell approximation). -/
theorem Tor_compWeq [HasCoequalizers 𝕃.Algebra] (M : R.RightMod) {N N' : R.Mod}
    (Γ : CellApprox R N) (w : N ⟶ N') (hw : Mod.weakEquivalences R w) (n : ℤ) (V : 𝕌)
    (h : 0 ≤ n + finrank ℝ V.1) :
    Tor M N' (Γ.compWeq R w hw) n V h = Tor M N Γ n V h :=
  rfl

omit [HasEqualizers 𝕃.Algebra] in
/-- Regression (group structure): with both `n + dim V ≥ 1` and `n + dim V ≥ 2` in scope, the group
and abelian group structures on `Tor_n^R(M, N)` agree reducibly, so `rw [mul_inv]` applies. -/
example [HasCoequalizers 𝕃.Algebra] (M : R.RightMod) (N : R.Mod) (Γ : CellApprox R N)
    (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) [Fact (1 ≤ n + finrank ℝ V.1)]
    [Fact (2 ≤ n + finrank ℝ V.1)] (x y : Tor M N Γ n V h) :
    (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  rw [mul_inv]

/-- Characterisation (derived functor): `Ext_R^n(−, N)` is invariant under a weak equivalence
`M → M'` (it sees `M` only through its cell approximation). -/
theorem Ext_compWeq {M M' : R.Mod} (N : R.Mod) (Γ : CellApprox R M) (w : M ⟶ M')
    (hw : Mod.weakEquivalences R w) (n : ℤ) (V : 𝕌) (h : 0 ≤ -n + finrank ℝ V.1) :
    Ext M' N (Γ.compWeq R w hw) n V h = Ext M N Γ n V h :=
  rfl

/-- Agreement (EKMM IV.1, notation): `Ext_R^n(M, N) = π_{-n}(F_R(ΓM, N))`, cohomological grading. -/
theorem Ext_eq_homotopyGroup (M N : R.Mod) (Γ : CellApprox R M) (n : ℤ) (V : 𝕌)
    (h : 0 ≤ -n + finrank ℝ V.1) :
    Ext M N Γ n V h = (R.functionSModule Γ.obj N).A.homotopyGroup (-n) V h :=
  rfl

/-- `E(M, g) : E(M, N) → E(M, N')`, postcomposition with an `R`-map `g : N → N'`; it
equalizes the two legs because `g` is `R`-linear. -/
def functionEqMap (M : R.Mod) {N N' : R.Mod} (g : N ⟶ N') :
    R.functionEq M N ⟶ R.functionEq M N' :=
  equalizer.lift (R.functionEqι M N ≫ (L.function.obj (Opposite.op M.obj.carrier)).map g.hom.hom)
    (by
      have hl : (L.function.obj (Opposite.op M.obj.carrier)).map g.hom.hom ≫
          R.functionLeft M N' = R.functionLeft M N ≫ (L.function.obj
            (Opposite.op ((L.smash.obj R.carrier.obj).obj M.obj.carrier))).map g.hom.hom :=
        (L.function.map M.obj.act.op).naturality g.hom.hom
      have hr : (L.function.obj (Opposite.op M.obj.carrier)).map g.hom.hom ≫
          R.functionRight M N' = R.functionRight M N ≫ (L.function.obj
            (Opposite.op ((L.smash.obj R.carrier.obj).obj M.obj.carrier))).map g.hom.hom := by
        simp only [functionRight]
        rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
        congr 1
        dsimp only [Functor.flip_obj_map]
        rw [reassoc_of% (shuffle_naturality_left' (L := L) _ R.carrier.obj M.obj.carrier),
          Category.assoc, Category.assoc, ← g.hom.comm, ← Functor.map_comp_assoc,
          ← Functor.map_comp_assoc]
        have hn := (L.adj M.obj.carrier).counit.naturality g.hom.hom
        dsimp only [Functor.comp_map, Functor.flip_obj_map, Functor.id_map] at hn
        rw [hn]
      rw [Category.assoc, Category.assoc, hl, hr, ← Category.assoc, ← Category.assoc,
        show R.functionEqι M N ≫ R.functionLeft M N = R.functionEqι M N ≫ R.functionRight M N
          from equalizer.condition _ _])

/-- `E(M, g)` commutes with the inclusions `E(M, −) → F_𝕃(M, −)`. -/
theorem functionEqMap_ι (M : R.Mod) {N N' : R.Mod} (g : N ⟶ N') :
    R.functionEqMap M g ≫ R.functionEqι M N' =
      R.functionEqι M N ≫ (L.function.obj (Opposite.op M.obj.carrier)).map g.hom.hom :=
  equalizer.lift_ι _ _

/-- `E(M, 𝟙) = 𝟙`. -/
theorem functionEqMap_id (M N : R.Mod) : R.functionEqMap M (𝟙 N) = 𝟙 _ := by
  refine equalizer.hom_ext ?_
  change R.functionEqMap M (𝟙 N) ≫ R.functionEqι M N = 𝟙 _ ≫ R.functionEqι M N
  rw [functionEqMap_ι, Category.id_comp]
  exact (congrArg _ ((L.function.obj _).map_id _)).trans (Category.comp_id _)

/-- `E(M, g ≫ g') = E(M, g) ≫ E(M, g')`. -/
theorem functionEqMap_comp (M : R.Mod) {N N' N'' : R.Mod} (g : N ⟶ N') (g' : N' ⟶ N'') :
    R.functionEqMap M (g ≫ g') = R.functionEqMap M g ≫ R.functionEqMap M g' := by
  refine equalizer.hom_ext ?_
  change R.functionEqMap M (g ≫ g') ≫ R.functionEqι M N'' =
    (R.functionEqMap M g ≫ R.functionEqMap M g') ≫ R.functionEqι M N''
  rw [Category.assoc, functionEqMap_ι, functionEqMap_ι, reassoc_of% (R.functionEqMap_ι M g)]
  exact congrArg _ ((L.function.obj _).map_comp g.hom.hom g'.hom.hom)

/-- `Ext_R^n(M, g) : Ext_R^n(M, N) → Ext_R^n(M, N')`, the map `π_{-n}` of
`F_R(ΓM, g) = S ∧_𝕃 E(ΓM, g)`. -/
def Ext.map {M N N' : R.Mod} (Γ : CellApprox R M)
    (g : N ⟶ N') (n : ℤ) (V : 𝕌) (h : 0 ≤ -n + finrank ℝ V.1) :
    Ext M N Γ n V h → Ext M N' Γ n V h :=
  Spectrum.homotopyGroupMap
    (𝕃.forget.map ((L.smash.obj L.sphere).map (R.functionEqMap Γ.obj g))) (-n) V h

/-- Characterisation (EKMM IV.1, functoriality of `F_R(ΓM, −)`): `Ext_R^n(M, −)` sends the
identity of `N` to the identity. -/
theorem Ext.map_id (M N : R.Mod) (Γ : CellApprox R M) (n : ℤ) (V : 𝕌)
    (h : 0 ≤ -n + finrank ℝ V.1) (x : Ext M N Γ n V h) :
    Ext.map R Γ (𝟙 N) n V h x = x := by
  simp only [Ext.map, functionEqMap_id, CategoryTheory.Functor.map_id]
  exact Spectrum.homotopyGroupMap_id_apply' _ _ _ _ x

/-- Characterisation (EKMM IV.1, functoriality of `F_R(ΓM, −)`): `Ext_R^n(M, −)` preserves
composition, `Ext(g ≫ g') = Ext(g') ∘ Ext(g)`. -/
theorem Ext.map_comp (M : R.Mod) {N N' N'' : R.Mod} (Γ : CellApprox R M) (g : N ⟶ N')
    (g' : N' ⟶ N'') (n : ℤ) (V : 𝕌) (h : 0 ≤ -n + finrank ℝ V.1) (x : Ext M N Γ n V h) :
    Ext.map R Γ (g ≫ g') n V h x = Ext.map R Γ g' n V h (Ext.map R Γ g n V h x) := by
  simp only [Ext.map, functionEqMap_comp, Functor.map_comp]
  exact Spectrum.homotopyGroupMap_comp_apply _ _ _ _ _ x

/-- Test (unproved): `Ext_R^n(R, N) ≅ π_{-n}(N)` for a cell approximation of `R` that is an
isomorphism. Not derivable over `LSmashStructure`: it needs `F_R(R, N) ≅ N` (an upstream lemma
`SAlgebra.functionSModule_self_iso`, absent), which needs `N ≅ F_𝕃(S, N)` for S-modules `N`, and
`LSmashStructure` does not record that. -/
def ExtSelfEquiv : Prop :=
  ∀ (N : R.Mod) (Γ : CellApprox R (L.selfRModule R)), IsIso Γ.hom →
    ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ -n + finrank ℝ V.1),
      Nonempty (Ext (L.selfRModule R) N Γ n V h ≃ Spectrum.upperHomotopyGroup N.obj.carrier.A n V h)

omit [HasEqualizers 𝕃.Algebra] in
/-- Agreement (EKMM IV.1.7): `E'^R_n(M) = Tor_n^R(E', M)`. -/
theorem homology_eq_Tor [HasCoequalizers 𝕃.Algebra] (E' : R.RightMod) (M : R.Mod)
    (Γ : CellApprox R M) (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) :
    homology E' M Γ n V h = Tor E' M Γ n V h :=
  rfl

omit [HasEqualizers 𝕃.Algebra] in
/-- Test (EKMM IV.1.7): `R`-homology is homotopy, `R^R_n(M) ≅ πₙ(M)`. -/
theorem homology_self_equiv [HasCoequalizers 𝕃.Algebra] (M : R.Mod) (Γ : CellApprox R M)
    (n : ℤ) (V : 𝕌) (h : 0 ≤ n + finrank ℝ V.1) :
    Nonempty (homology (rightModOfHom (𝟙 R.carrier.obj) (Category.comp_id _)
      (by simp only [Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp])) M Γ n V h ≃ Spectrum.homotopyGroup M.obj.carrier.A n V h) :=
  Tor_self_equiv R M Γ n V h

/-- Agreement (EKMM IV.1.7): `E^n_R(M) = Ext_R^n(M, E)`. -/
theorem cohomology_eq_Ext (E M : R.Mod) (Γ : CellApprox R M) (n : ℤ) (V : 𝕌)
    (h : 0 ≤ -n + finrank ℝ V.1) :
    cohomology E M Γ n V h = Ext M E Γ n V h :=
  rfl

/-- Characterisation: `E^n_R(−)` is invariant under a weak equivalence `M → M'`. -/
theorem cohomology_compWeq (E : R.Mod) {M M' : R.Mod} (Γ : CellApprox R M) (w : M ⟶ M')
    (hw : Mod.weakEquivalences R w) (n : ℤ) (V : 𝕌) (h : 0 ≤ -n + finrank ℝ V.1) :
    cohomology E M' (Γ.compWeq R w hw) n V h = cohomology E M Γ n V h :=
  rfl

/-- Test (unproved, EKMM IV.1.7): `E^n_R(R) ≅ π_{-n}(E)` for a cell approximation of `R` that is
an isomorphism. It is the case `N = E` of `ExtSelfEquiv` (`cohomology_eq_Ext` is `rfl`), and is
blocked by the same missing lemma `F_R(R, E) ≅ E`. -/
def CohomologySelfEquiv : Prop :=
  ∀ (E : R.Mod) (Γ : CellApprox R (L.selfRModule R)), IsIso Γ.hom →
    ∀ (n : ℤ) (V : 𝕌) (h : 0 ≤ -n + finrank ℝ V.1),
      Nonempty (cohomology E (L.selfRModule R) Γ n V h ≃
        Spectrum.upperHomotopyGroup E.obj.carrier.A n V h)

/-- `CohomologySelfEquiv` is a corollary of `ExtSelfEquiv`. -/
theorem ExtSelfEquiv.cohomologySelfEquiv (hExt : ExtSelfEquiv R) :
    CohomologySelfEquiv R :=
  hExt

end SAlgebra

namespace CommSAlgebra

variable [HasEqualizers 𝕃.Algebra] [HasCoequalizers 𝕃.Algebra] {R : L.CommSAlgebra}
  {hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _} {K M N : R.Mod}

/-- Characterisation (EKMM III.7.5): `π` is the unique map out of `F_R(M, N) ∧_R F_R(K, M)`
restricting to the `∧_S` pairing. -/
theorem CompositionPairing.pairing_unique (P : R.CompositionPairing hsymm K M N)
    (g : SAlgebra.relSmash (⟨R.functionSModule M N, P.ract, P.ract_assoc, P.ract_unit,
        P.isSModule_right⟩ : R.RightMod)
      (⟨⟨R.functionSModule K M, P.act, P.act_assoc, P.act_unit⟩, P.isSModule_left⟩ : R.Mod) ⟶
        R.functionSModule K N)
    (hg : SAlgebra.relSmashπ _ _ ≫ g = R.functionSModuleComp hsymm K M N) : g = P.pairing :=
  coequalizer.hom_ext (hg.trans P.pairing_eq.symm)

/-- Characterisation (EKMM III.7.5): the `∧_S` pairing is `R`-balanced,
`π(f r, g) = π(f, r g)`. -/
theorem CompositionPairing.comp_balanced (P : R.CompositionPairing hsymm K M N) :
    (L.smash.map P.ract).app (R.functionSModule K M) ≫ R.functionSModuleComp hsymm K M N =
      (L.assoc (R.functionSModule M N) R.carrier.obj (R.functionSModule K M)).hom ≫
        (L.smash.obj (R.functionSModule M N)).map P.act ≫ R.functionSModuleComp hsymm K M N := by
  rw [← P.pairing_eq]
  have h := coequalizer.condition_assoc ((L.smash.map P.ract).app (R.functionSModule K M))
    ((L.assoc (R.functionSModule M N) R.carrier.obj (R.functionSModule K M)).hom ≫
      (L.smash.obj (R.functionSModule M N)).map P.act) P.pairing
  simp only [Category.assoc] at h
  exact h

omit [HasEqualizers 𝕃.Algebra] in
/-- `X ∧ −` carries a coequalizer projection to an epimorphism (it is isomorphic, by `τ`,
to the left adjoint `− ∧ X`). -/
theorem CompositionPairing.epi_smash_coequalizerπ (X : 𝕃.Algebra) {Y Z : 𝕃.Algebra}
    (a b : Y ⟶ Z) : Epi ((L.smash.obj X).map (coequalizer.π a b)) := by
  have := (L.adj X).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize (L.smash.obj X) := preservesColimits_of_natIso
    (NatIso.ofComponents (F := L.smash.flip.obj X) (G := L.smash.obj X) (fun W => L.braid W X)
      (fun g => L.braid_naturality_left g X))
  have hc := isColimitOfHasCoequalizerOfPreservesColimit (L.smash.obj X) a b
  exact ⟨fun _ _ e => Cofork.IsColimit.hom_ext hc e⟩

/-- Characterisation (EKMM III.7.1, III.7.5): the `∧_S` pairing is `R`-linear in its second
variable, `r π(f, g) = π(f, r g)`, into `F_R(K, N)` with its action. -/
theorem CompositionPairing.comp_linear (P : R.CompositionPairing hsymm K M N) :
    (L.smash.obj R.carrier.obj).map (R.functionSModuleComp hsymm K M N) ≫ P.tact =
      L.shuffle R.carrier.obj (R.functionSModule M N) (R.functionSModule K M) ≫
        (L.smash.obj (R.functionSModule M N)).map P.act ≫ R.functionSModuleComp hsymm K M N := by
  rw [← P.pairing_eq, Functor.map_comp, Category.assoc, P.pairing_linear,
    reassoc_of% P.sact_eq]

/-- Characterisation (EKMM III.7.1): the action on `F_R(M, N) ∧_R F_R(K, M)` is the unique map
acting through `F_R(K, M)` on the quotient `∧_S → ∧_R`. -/
theorem CompositionPairing.sact_unique (P : R.CompositionPairing hsymm K M N)
    (s : (L.smash.obj R.carrier.obj).obj (SAlgebra.relSmash
        (⟨R.functionSModule M N, P.ract, P.ract_assoc, P.ract_unit, P.isSModule_right⟩ :
          R.RightMod)
        (⟨⟨R.functionSModule K M, P.act, P.act_assoc, P.act_unit⟩, P.isSModule_left⟩ : R.Mod)) ⟶
      SAlgebra.relSmash
        (⟨R.functionSModule M N, P.ract, P.ract_assoc, P.ract_unit, P.isSModule_right⟩ :
          R.RightMod)
        (⟨⟨R.functionSModule K M, P.act, P.act_assoc, P.act_unit⟩, P.isSModule_left⟩ : R.Mod))
    (hs : (L.smash.obj R.carrier.obj).map (SAlgebra.relSmashπ _ _) ≫ s =
      L.shuffle R.carrier.obj (R.functionSModule M N) (R.functionSModule K M) ≫
        (L.smash.obj (R.functionSModule M N)).map P.act ≫ SAlgebra.relSmashπ
          (⟨R.functionSModule M N, P.ract, P.ract_assoc, P.ract_unit, P.isSModule_right⟩ :
            R.RightMod)
          (⟨⟨R.functionSModule K M, P.act, P.act_assoc, P.act_unit⟩, P.isSModule_left⟩ : R.Mod)) :
    s = P.sact := by
  have := CompositionPairing.epi_smash_coequalizerπ (L := L) R.carrier.obj
    ((L.smash.map P.ract).app (R.functionSModule K M))
    ((L.assoc (R.functionSModule M N) R.carrier.obj (R.functionSModule K M)).hom ≫
      (L.smash.obj (R.functionSModule M N)).map P.act)
  exact this.left_cancellation _ _ (hs.trans P.sact_eq.symm)

/-- Characterisation (EKMM III.7.5): a composition pairing is fixed by its actions on the three
function modules; the action on `∧_R` and `π` are then forced. -/
theorem CompositionPairing.ext_of_actions (P Q : R.CompositionPairing hsymm K M N)
    (hr : P.ract = Q.ract) (ha : P.act = Q.act) (ht : P.tact = Q.tact) : P = Q := by
  obtain ⟨r, ra, ru, re, sr, a, aa, au, ae, sl, p, pe, t, ta, tu, te, st, s, se, pl⟩ := P
  obtain ⟨r', ra', ru', re', sr', a', aa', au', ae', sl', p', pe', t', ta', tu', te', st', s', se',
    pl'⟩ := Q
  cases hr
  cases ha
  cases ht
  have hp : p = p' := coequalizer.hom_ext (pe.trans pe'.symm)
  cases hp
  have := CompositionPairing.epi_smash_coequalizerπ (L := L) R.carrier.obj
    ((L.smash.map r).app (R.functionSModule K M))
    ((L.assoc (R.functionSModule M N) R.carrier.obj (R.functionSModule K M)).hom ≫
      (L.smash.obj (R.functionSModule M N)).map a)
  have hs : s = s' := this.left_cancellation _ _ (se.trans se'.symm)
  cases hs
  rfl

end CommSAlgebra

end LSmashStructure

end CoordinateFree

namespace CellApproxSanity

open CategoryTheory Limits CoordinateFree BasedSetModel CellModuleSanity

/-- The identity of a module is a weak equivalence. -/
theorem weakEquivalences_id {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {𝕃 : Monad (Spectrum (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
    (R : L.SAlgebra) (M : R.Mod) : LSmashStructure.SAlgebra.Mod.weakEquivalences R (𝟙 M) := by
  intro V k x
  refine Eq.subst (motive := fun φ => Function.Bijective φ) ?_ Function.bijective_id
  funext p
  induction p using Quotient.inductionOn' with
  | h p => rfl

/-- A real example: a cell module with the identity is a cell approximation of itself, here the
cofiber of a sphere module in its cone, in the smash structure of based sets. -/
theorem exists_cellApprox_cofiber :
    ∃ Γ : LSmashStructure.SAlgebra.CellApprox sphereAlgebra cofiber, Γ.obj = cofiber :=
  ⟨⟨cofiber, isCellRModule_cofiber, 𝟙 cofiber, weakEquivalences_id _ _⟩, rfl⟩

/-- A non-example: the sphere as a module over itself is not a cell module, so it is no cell
approximation of itself, although its identity is a weak equivalence. -/
theorem cellApprox_obj_ne_sphereModule
    (Γ : LSmashStructure.SAlgebra.CellApprox sphereAlgebra sphereModule) : Γ.obj ≠ sphereModule :=
  fun h => not_isCellRModule_selfRModule (h ▸ Γ.isCell)

end CellApproxSanity
