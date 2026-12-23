import Canon.HigherCat.CoherentNat.Witnesses.Invariance
import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.InvertibleTheory.Sanity
import Canon.HigherCat.PicardCompletion
import Canon.HigherCat.PicardCompletion.Witnesses.GrouplikeGamma
import Canon.Lemmas.HigherCat.GammaSmashLeftUnit
import Canon.Lemmas.HigherCat.HoCatLine

/-!
# The completion of a monoid of idempotents

A commutative monoid in which `a + a = a` for every `a`, as a symmetric monoidal `∞`-groupoid
with only identity morphisms, has the point as its group completion. A functor `f` from it to a
grouplike `Γ`-space satisfies `f + f = f` up to homotopy, coherently in the space of all of them,
and the shear map of the target is an equivalence, so that space is contractible.

## Main results

* `HigherCat.isWeakEquivalence_toUnit_coherentNat_of_doubling`: the formal argument.
* `HigherCat.isPicardCompletion_toPUnit_of_add_self`: the map to the point is a completion.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  TensorCat

namespace HigherCat

section Doubling

variable {D : Type} [SmallCategory D] {F G G₁ G₂ : D ⥤ SSet.{u}}

/-- The pair of two coherent transformations, as one into the product. -/
def coherentNat.prodLift (F G₁ G₂ : D ⥤ SSet.{u}) :
    coherentNat F G₁ ⊗ coherentNat F G₂ ⟶ coherentNat F (G₁ ⊗ G₂) where
  app _ := ↾fun φ => ⟨fun n σ => lift (φ.1.1 n σ) (φ.2.1 n σ), fun k n θ σ => by
    refine (Eq.trans ?_ (congrArg₂ lift (φ.1.2 k n θ σ) (φ.2.2 k n θ σ))).trans
      (comp_lift _ _ _).symm
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [Category.assoc] <;> rfl⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    funext n σ
    exact (comp_lift (F.obj σ.left ◁ (Δ[n] ◁ SSet.stdSimplex.map f.unop))
      (φ.1.1 n σ) (φ.2.1 n σ)).symm

/-- Coherent transformations composed into a product are the pairs of the composites. -/
theorem coherentNat.postcomp_lift (F : D ⥤ SSet.{u}) (β₁ : G ⟶ G₁) (β₂ : G ⟶ G₂) :
    coherentNat.postcomp F (lift β₁ β₂) =
      lift (coherentNat.postcomp F β₁) (coherentNat.postcomp F β₂) ≫
        coherentNat.prodLift F G₁ G₂ := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
  funext n σ
  exact comp_lift _ _ _

/-- Let `S` be a functor of shapes with three maps `a`, `b`, `c` to the identity and a section `z`
of `a` and `b` whose composite with `c` passes through a functor on which `G` is contractible,
and let the map of `G` induced by `a` and `b` be a weak equivalence into `G × G`. If a map
`δ : F ⟶ F ∘ S` is a section of all three, then the coherent transformations from `F` to `G`
form a contractible space. -/
theorem isWeakEquivalence_toUnit_coherentNat_of_doubling {S N : D ⥤ D} {a b c : S ⟶ 𝟭 D}
    {z : 𝟭 D ⟶ S} {p : 𝟭 D ⟶ N} {q : N ⟶ 𝟭 D} (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hza : z ≫ a = 𝟙 _) (hzb : z ≫ b = 𝟙 _) (hzc : z ≫ c = p ≫ q)
    (hN : ∀ d, IsWeakEquivalence (toUnit (G.obj (N.obj d))))
    (hshear : ∀ d, IsWeakEquivalence (lift (G.map (a.app d)) (G.map (b.app d))))
    (δ : F ⟶ S ⋙ F) (ha : δ ≫ Functor.whiskerRight a F = 𝟙 F)
    (hb : δ ≫ Functor.whiskerRight b F = 𝟙 F) (hc : δ ≫ Functor.whiskerRight c F = 𝟙 F) :
    IsWeakEquivalence (toUnit (coherentNat F G)) := by
  have hS : ∀ d, SSet.KanComplex ((S ⋙ G).obj d) := fun d => hG _
  have hN' : ∀ d, SSet.KanComplex ((N ⋙ G).obj d) := fun d => hG _
  have hGG : ∀ d, SSet.KanComplex ((G ⊗ G).obj d) := fun d =>
    have := hG d
    kanComplex_tensor (G.obj d) (G.obj d)
  have hT : ∀ d, SSet.KanComplex ((𝟙_ (D ⥤ SSet.{u})).obj d) := fun _ =>
    have := kanComplex_stdSimplex_zero.{u}
    (kanComplex_of_isIso ((SemiCartesianMonoidalCategory.isTerminalTensorUnit
      (C := SSet.{u})).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom :
      SSet.KanComplex (𝟙_ SSet.{u}))
  have kS := coherentNat.kanComplex_of_kanComplex (F := F) hS
  have kN := coherentNat.kanComplex_of_kanComplex (F := F) hN'
  have kG := coherentNat.kanComplex_of_kanComplex (F := F) hG
  have kGG := coherentNat.kanComplex_of_kanComplex (F := F) hGG
  have kT := coherentNat.kanComplex_of_kanComplex (F := F) hT
  let g : coherentNat F G ⟶ coherentNat F (S ⋙ G) :=
    coherentNat.reindex S F G ≫ coherentNat.precomp δ (S ⋙ G)
  let zX : coherentNat F G ⟶ coherentNat F (S ⋙ G) :=
    coherentNat.postcomp F (Functor.whiskerRight z G)
  have hg : ∀ w : S ⟶ 𝟭 D, δ ≫ Functor.whiskerRight w F = 𝟙 F →
      HomotopyClass.mk (g ≫ coherentNat.postcomp F (Functor.whiskerRight w G)) =
        HomotopyClass.mk (𝟙 (coherentNat F G)) := by
    intro w hw
    have h := HomotopyClass.mk_comp_congr_left (coherentNat.homotopyClass_reindex_of_natTrans w F G)
      (coherentNat.precomp δ G)
    simp only [g, Category.assoc] at h ⊢
    rw [← coherentNat.precomp_postcomp]
    refine h.trans (congrArg HomotopyClass.mk ?_)
    refine (congrArg (coherentNat.reindex (𝟭 D) F G ≫ ·)
      (coherentNat.precomp_comp δ (Functor.whiskerRight w F) G).symm).trans ?_
    refine (congrArg (fun t => coherentNat.reindex (𝟭 D) F G ≫ coherentNat.precomp t G) hw).trans ?_
    exact (congrArg (coherentNat.reindex (𝟭 D) F G ≫ ·) (coherentNat.precomp_id F G)).trans rfl
  have hz : ∀ (w : S ⟶ 𝟭 D) (v : 𝟭 D ⟶ 𝟭 D), z ≫ w = v →
      zX ≫ coherentNat.postcomp F (Functor.whiskerRight w G) =
        coherentNat.postcomp F (Functor.whiskerRight v G) := by
    rintro w v rfl
    rw [Functor.whiskerRight_comp]
    exact (coherentNat.postcomp_comp F _ _).symm
  have hid : coherentNat.postcomp F (Functor.whiskerRight (𝟙 (𝟭 D)) G) = 𝟙 _ := by
    rw [Functor.whiskerRight_id']
    exact coherentNat.postcomp_id F G
  -- the two maps have the same composite with the shear map
  have hgz : HomotopyClass.mk g = HomotopyClass.mk zX := by
    let ab : S ⋙ G ⟶ G ⊗ G :=
      lift (Functor.whiskerRight a G) (Functor.whiskerRight b G)
    refine (coherentNat.isWeakEquivalence_postcomp_of_levelwise F (β := ab) (fun d => hshear d) hS
      hGG).mk_eq_of_comp_eq ?_
    simp only [ab, coherentNat.postcomp_lift, ← Category.assoc, comp_lift]
    refine HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_lift_congr ?_ ?_) _
    · exact (hg a ha).trans (congrArg HomotopyClass.mk ((hz a _ hza).trans hid)).symm
    · exact (hg b hb).trans (congrArg HomotopyClass.mk ((hz b _ hzb).trans hid)).symm
  -- the zero map passes through a contractible space
  let P := coherentNat.postcomp F (Functor.whiskerRight p G)
  let Q := coherentNat.postcomp F (Functor.whiskerRight q G)
  have hPQ : HomotopyClass.mk (𝟙 (coherentNat F G)) = HomotopyClass.mk (P ≫ Q) := by
    refine (hg c hc).symm.trans ((HomotopyClass.mk_comp_congr_left hgz _).trans ?_)
    rw [hz c _ hzc, Functor.whiskerRight_comp]
    exact congrArg _ (coherentNat.postcomp_comp F _ _)
  let toT : coherentNat F (N ⋙ G) ⟶ coherentNat F (𝟙_ (D ⥤ SSet.{u})) :=
    coherentNat.postcomp F (toUnit (N ⋙ G))
  obtain ⟨h, hh, -⟩ :=
    (coherentNat.isWeakEquivalence_postcomp_of_levelwise F (fun d => hN d) hN'
      hT).exists_homotopyInverse
  let t₀ := coherentNat.ofNatTrans (toUnit F)
  have hto : toT = SSet.const t₀ := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    funext n σ
    exact toUnit_unique _ _
  have hx : HomotopyClass.mk (𝟙 (coherentNat F G)) =
      HomotopyClass.mk (SSet.const (Q.app _ (h.app _ t₀))) := by
    refine hPQ.trans ?_
    have e : toT ≫ h ≫ Q = SSet.const (Q.app _ (h.app _ t₀)) := by
      rw [hto, SSet.const_comp]
      rfl
    have e' := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right P hh.symm) Q
    simp only [Category.comp_id, Category.assoc] at e'
    refine e'.trans (congrArg HomotopyClass.mk ((congrArg (P ≫ ·) e).trans ?_))
    exact SSet.comp_const _ _
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.const (Q.app _ (h.app _ t₀))) ?_
    (congrArg _ (toUnit_unique _ _))
  rw [SSet.comp_const]
  exact hx.symm

end Doubling

open SegalGamma

section Idempotent

variable (M : Type) [AddCommMonoid M] {n : ℕ}

/-- The sum of the pushes forward along two natural maps from the identity of `Γ` to a functor
`Φ`, as a map of the `Γ`-object of a commutative monoid to its restriction along `Φ`. -/
def gammaConst.sumPush {Φ : SegalGamma ⥤ SegalGamma} (z z' : 𝟭 SegalGamma ⟶ Φ) :
    (gammaConst n).obj (AddCommMonCat.of M) ⟶
      Φ ⋙ (gammaConst n).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun _ => discrete.map (X := Fin m → M) (Y := Fin (Φ.obj m) → M)
        (↾fun a => gammaPush (z.app m).hom.toFun a + gammaPush (z'.app m).hom.toFun a)
      naturality := fun k l g => rfl }
  naturality m m' f := by
    refine NatTrans.ext (funext fun k => ?_)
    refine (discrete.map_comp _ _).symm.trans (Eq.trans (congrArg discrete.map ?_)
      (discrete.map_comp _ _))
    ext (a : Fin m → M)
    have h : ∀ w : 𝟭 SegalGamma ⟶ Φ,
        gammaPush (w.app m').hom.toFun (gammaPush f.hom.toFun a) =
          gammaPush (Φ.map f).hom.toFun (gammaPush (w.app m).hom.toFun a) := fun w => by
      rw [gammaPush_comp _ _ (w.app m').hom.map_point, gammaPush_comp _ _ (Φ.map f).hom.map_point]
      exact congrArg (fun g => gammaPush (M := M) g a)
        (congrArg (fun g => g.hom.toFun) (w.naturality f))
    exact congrFun ((congrArg₂ (· + ·) (h z) (h z')).trans (gammaPush_add _ _ _).symm :
      gammaPush (z.app m').hom.toFun (gammaPush f.hom.toFun a) +
        gammaPush (z'.app m').hom.toFun (gammaPush f.hom.toFun a) = _) _

variable {M}

/-- The map `-` of `- ∧ ⟨2⟩` to the identity given by a map `⟨2⟩ ⟶ ⟨1⟩`. -/
def fromDouble (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
    smashRight.obj (2 : ℕ) ⟶ 𝟭 SegalGamma :=
  smashRight.map g ≫ smashRightOneIso.hom

/-- The map of the identity to `- ∧ ⟨2⟩` given by a map `⟨1⟩ ⟶ ⟨2⟩`. -/
def toDouble (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ)) :
    𝟭 SegalGamma ⟶ smashRight.obj (2 : ℕ) :=
  smashRightOneIso.inv ≫ smashRight.map g

/-- The composite of the maps given by `g` and `g'` is the map given by their composite. -/
theorem toDouble_fromDouble (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ))
    (g' : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
    toDouble g ≫ fromDouble g' =
      smashRightOneIso.inv ≫ smashRight.map (g ≫ g') ≫ smashRightOneIso.hom := by
  simp [toDouble, fromDouble]

/-- The composite of sections is the identity. -/
theorem toDouble_fromDouble_of_eq_id {g : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ)}
    {g' : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : g ≫ g' = 𝟙 _) :
    toDouble g ≫ fromDouble g' = 𝟙 _ := by
  simp [toDouble_fromDouble, h]

/-- A map given by a map through `⟨0⟩` pushes every tuple forward to zero. -/
theorem gammaPush_toDouble_fromDouble_eq_zero {g : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ)}
    {g' : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} {p : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)}
    {q : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)} (h : g ≫ g' = p ≫ q) (m : SegalGamma)
    (a : Fin m → M) :
    gammaPush ((toDouble g ≫ fromDouble g').app m).hom.toFun a = 0 := by
  let f₁ : m ⟶ (smashRight.obj (0 : ℕ)).obj m :=
    smashRightOneIso.inv.app m ≫ (smashRight.map p).app m
  let f₂ : (smashRight.obj (0 : ℕ)).obj m ⟶ m :=
    (smashRight.map q).app m ≫ smashRightOneIso.hom.app m
  have e : (toDouble g ≫ fromDouble g').app m = f₁ ≫ f₂ := by
    rw [toDouble_fromDouble, h]
    simp [f₁, f₂]
  rw [e]
  refine (gammaPush_comp _ _ f₂.hom.map_point a).symm.trans ?_
  funext j
  have h0 : ∀ i : Fin ((smashRight.obj (0 : ℕ)).obj m), False := fun i => by
    have : i.val < (show ℕ from m) * 0 := i.2
    simp at this
  exact Finset.sum_eq_zero fun i _ => (h0 i).elim

/-- Let `M` be a commutative monoid in which every element is idempotent and `Q` a higher Picard
groupoid, with no direction of morphisms. The symmetric monoidal functors from `M` to `Q` form a
contractible space: there is only the trivial one. -/
theorem isWeakEquivalence_toUnit_core_of_add_self (hM : ∀ a : M, a + a = a)
    {Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0} (hQ : IsHigherPicardGroupoid Q) :
    IsWeakEquivalence
      (toUnit (symmMonoidalFun ((gammaConst 0).obj (AddCommMonCat.of M)) Q).core) := by
  have hK : ∀ (m : SegalGamma) K, SSet.KanComplex ((Q.obj m).obj K) := fun m K =>
    (hQ.1.2 m).2.1 K.unop
  have hinv : ∀ (K : (Fin 0 → SimplexCategory)ᵒᵖ) (x : ((Q.obj (1 : ℕ)).obj K) _⦋0⦌),
      ∃ (q : ((Q.obj (2 : ℕ)).obj K) _⦋0⦌) (e : ((Q.obj (0 : ℕ)).obj K) _⦋0⦌),
        SSet.π₀.mk (((Q.map (segalMorphism 2 0)).app K).app _ q) = SSet.π₀.mk x ∧
          SSet.π₀.mk (((Q.map foldMorphism).app K).app _ q) =
            SSet.π₀.mk (((Q.map unitMorphism).app K).app _ e) := by
    intro K x
    obtain rfl : K = op (zeroIndex 0) := unop_injective (funext fun i => i.elim0)
    obtain ⟨y, q, e, h₁, -, h₂⟩ := hQ.2.1 x
    exact ⟨q, e, h₁, h₂⟩
  let ι₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) := ofFun ![1]
  let ι₁ : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) := ofFun ![2]
  let p₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := ofFun ![0]
  have e₀₀ : ι₀ ≫ segalMorphism 2 0 = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have e₀₁ : ι₀ ≫ segalMorphism 2 1 = p₀ ≫ unitMorphism := SegalGamma.hom_ext (by decide)
  have e₁₀ : ι₁ ≫ segalMorphism 2 0 = p₀ ≫ unitMorphism := SegalGamma.hom_ext (by decide)
  have e₁₁ : ι₁ ≫ segalMorphism 2 1 = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have e₀ : ι₀ ≫ foldMorphism = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have e₁ : ι₁ ≫ foldMorphism = 𝟙 _ := SegalGamma.hom_ext (by decide)
  have happ : ∀ g, (fromDouble g).app (1 : ℕ) = g := fun g => SegalGamma.hom_ext fun x => by
    have hv : ∀ y, (smashRightOneIso.hom.app (1 : ℕ)).hom.toFun y =
        (oneSmashRightIso.hom.app (1 : ℕ)).hom.toFun y := fun y => Fin.ext
      ((smashRightOneIso_hom_app_hom_toFun_val 1 y).trans
        (oneSmashRightIso_hom_app_hom_toFun_val 1 y).symm)
    refine (hv _).trans ((congrArg (fun f => f.hom.toFun x)
      (smashRight_map_app_one_comp_oneSmashRightIso_hom_app g)).trans ?_)
    exact congrArg g.hom.toFun (Fin.ext (oneSmashRightIso_hom_app_hom_toFun_val 2 x))
  let A := (gammaConst 0).obj (AddCommMonCat.of M)
  let P := CategoryTheory.Prod.snd SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ
  let C := P ⋙ (NUpleSimplicialSpace.cell.{0} 0).obj (zeroIndex 0)
  let F : SegalGamma × (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} := Functor.uncurry.obj A ⊗ C
  let pr : ∀ {Φ Ψ : SegalGamma ⥤ SegalGamma}, (Φ ⟶ Ψ) →
      (Φ.prod (𝟭 (Fin 0 → SimplexCategory)ᵒᵖ) ⟶ Ψ.prod (𝟭 _)) := fun t => NatTrans.prod t (𝟙 _)
  let S := (smashRight.obj (2 : ℕ)).prod (𝟭 (Fin 0 → SimplexCategory)ᵒᵖ)
  let s := gammaConst.sumPush M (n := 0) (toDouble ι₀) (toDouble ι₁)
  let δ : F ⟶ S ⋙ F :=
    Functor.uncurry.map s ⊗ₘ
      ({ app := fun d => 𝟙 (C.obj d), naturality := fun d d' f => by simp; rfl } : C ⟶ S ⋙ C)
  have hδ : ∀ g, (∀ (m : SegalGamma) (a : Fin m → M),
      gammaPush ((toDouble ι₀ ≫ fromDouble g).app m).hom.toFun a +
        gammaPush ((toDouble ι₁ ≫ fromDouble g).app m).hom.toFun a = a) →
      δ ≫ Functor.whiskerRight (pr (fromDouble g)) F = 𝟙 F := by
    intro g hg
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨m, K⟩ := d
    refine Prod.ext ?_ ?_
    · show gammaPush ((fromDouble g).app m).hom.toFun
          (gammaPush ((toDouble ι₀).app m).hom.toFun x.1 +
            gammaPush ((toDouble ι₁).app m).hom.toFun x.1) = (x.1 : Fin m → M)
      exact (gammaPush_add _ _ _).trans ((congrArg₂ (· + ·)
        (gammaPush_comp _ _ ((fromDouble g).app m).hom.map_point _)
        (gammaPush_comp _ _ ((fromDouble g).app m).hom.map_point _)).trans (hg m x.1))
    · exact congrArg ULift.up (ConcreteCategory.congr_hom
        (((NUpleSimplicialSpace.cellSet 0).obj (zeroIndex 0)).map_id K) x.2.down)
  have hd : ∀ (m : SegalGamma) (a : Fin m → M),
      gammaPush (NatTrans.app (𝟙 (𝟭 SegalGamma)) m).hom.toFun a = a := fun m a => gammaPush_id a
  refine isWeakEquivalence_toUnit_coherentNat_of_doubling (F := F) (G := Functor.uncurry.obj Q)
    (S := S) (N := (smashRight.obj (0 : ℕ)).prod (𝟭 _)) (a := pr (fromDouble (segalMorphism 2 0)))
    (b := pr (fromDouble foldMorphism)) (c := pr (fromDouble (segalMorphism 2 1)))
    (z := pr (toDouble ι₀)) (p := pr (smashRightOneIso.inv ≫ smashRight.map p₀))
    (q := pr (smashRight.map unitMorphism ≫ smashRightOneIso.hom)) (fun d => hK d.1 d.2)
    ?_ ?_ ?_ ?_ ?_ δ (hδ _ fun m a => ?_) (hδ _ fun m a => ?_) (hδ _ fun m a => ?_)
  · refine NatTrans.ext (funext fun d => CategoryTheory.Prod.hom_ext ?_ (Category.comp_id _))
    exact NatTrans.congr_app (toDouble_fromDouble_of_eq_id e₀₀) d.1
  · refine NatTrans.ext (funext fun d => CategoryTheory.Prod.hom_ext ?_ (Category.comp_id _))
    exact NatTrans.congr_app (toDouble_fromDouble_of_eq_id e₀) d.1
  · refine NatTrans.ext (funext fun d => CategoryTheory.Prod.hom_ext ?_ rfl)
    show (toDouble ι₀ ≫ fromDouble (segalMorphism 2 1)).app d.1 =
      ((smashRightOneIso.inv ≫ smashRight.map p₀) ≫
        smashRight.map unitMorphism ≫ smashRightOneIso.hom).app d.1
    refine (NatTrans.congr_app ((toDouble_fromDouble ι₀ _).trans ?_) d.1)
    rw [e₀₁, Functor.map_comp]
    simp
  · intro d
    obtain ⟨m, K⟩ := d
    have e : (smashRight.obj (0 : ℕ)).obj m = (0 : ℕ) := Nat.mul_zero m
    show IsWeakEquivalence (toUnit ((Q.obj ((smashRight.obj (0 : ℕ)).obj m)).obj K))
    rw [e]
    have hseg := hQ.1.1.2 0 K
    have hiso : IsIso (toUnit (∏ᶜ fun _ : Fin 0 => (Q.obj (1 : ℕ)).obj K)) :=
      ⟨Pi.lift fun i => i.elim0, Limits.Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩
    rw [toUnit_unique (toUnit _)
      (Pi.lift (fun β : Fin 0 => (Q.map (segalMorphism 0 β)).app K) ≫ toUnit _)]
    exact hseg.comp (isWeakEquivalence_of_isIso _)
  · intro d
    refine Eq.mpr (congrArg IsWeakEquivalence ?_)
      (hQ.1.1.isWeakEquivalence_shear_app hK d.2 (hinv d.2) (happ (segalMorphism 2 0))
        (happ foldMorphism) d.1)
    show lift (((Q.map ((fromDouble _).app d.1)).app d.2) ≫ (Q.obj d.1).map (𝟙 d.2))
        (((Q.map ((fromDouble _).app d.1)).app d.2) ≫ (Q.obj d.1).map (𝟙 d.2)) = _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.comp_id, Category.comp_id]
  · rw [toDouble_fromDouble_of_eq_id e₀₀, gammaPush_toDouble_fromDouble_eq_zero e₁₀, hd, add_zero]
  · rw [toDouble_fromDouble_of_eq_id e₀, toDouble_fromDouble_of_eq_id e₁, hd]
    exact funext fun i => hM (a i)
  · rw [toDouble_fromDouble_of_eq_id e₁₁, gammaPush_toDouble_fromDouble_eq_zero e₀₁, hd, zero_add]

/-- The map from a commutative monoid of idempotents to the point exhibits the point as its
Picard completion, the monoid having no direction of morphisms. -/
theorem isPicardCompletion_toPUnit_of_add_self (hM : ∀ a : M, a + a = a) :
    IsPicardCompletion ((gammaConst 0).map
      (AddCommMonCat.ofHom (0 : M →+ PUnit.{1}))) := by
  refine ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 0 M,
    ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 0 PUnit.{1},
      fun x => (InvertibleTheorySanity.isInvertibleObj_gammaConst_iff PUnit.{1} x).2
        (isAddUnit_of_subsingleton _),
      fun j _ h => absurd h (by omega)⟩, fun Q hQ => ?_⟩
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_toUnit_core_of_add_self hM hQ) ?_
  rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  exact isWeakEquivalence_toUnit_core_of_add_self (fun _ => Subsingleton.elim _ _) hQ

end Idempotent

end HigherCat
