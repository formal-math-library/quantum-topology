import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Subfunctor.Basic

universe u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace AlgebraicGroup

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The `R`-points `𝔤(R) = ker(G(k[ε] ⊗_k R) → G(R))`, `ε ↦ 0`, of the Lie algebra of `G`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, unnumbered, p. 29.
Catalogue: nt-con-centralizer-group-scheme. -/
def lieAlgebraPoints (R : CommAlgCat.{u} k) :
    Subgroup (G.obj (CommAlgCat.of k (DualNumber k) ⊗ R)) :=
  (G.map ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) ▷ R) ≫ (λ_ R).hom)).hom.ker

/-- The Lie algebra `𝔤` of `G` as a functor `R ↦ 𝔤(R)` (written multiplicatively, `1 + εX`).
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, unnumbered, p. 29.
Catalogue: nt-con-centralizer-group-scheme. -/
def lieAlgebraFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (lieAlgebraPoints G R)
  map {R S} f := GrpCat.ofHom <| (((tensorLeft (CommAlgCat.of k (DualNumber k)) ⋙ G).map f).hom.comp
    (Subgroup.subtype _)).codRestrict _ fun x => by
      have h : CommAlgCat.of k (DualNumber k) ◁ f ≫
          (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) ▷ S) ≫ (λ_ S).hom =
          ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) ▷ R) ≫ (λ_ R).hom) ≫ f := by
        rw [← Category.assoc, whisker_exchange, Category.assoc]
        exact (congrArg (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) ▷ R ≫ ·)
          (leftUnitor_naturality f)).trans (Category.assoc _ _ _).symm
      have hx := congrArg (fun φ => (G.map φ).hom x.1) h
      have h1 := MonoidHom.mem_ker.mp x.2
      simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp,
        Function.comp_apply] at hx h1
      exact MonoidHom.mem_ker.mpr (by
        simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply]
        exact hx.trans (by rw [h1, map_one]))
  map_id R := GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext
    (congrArg (fun φ => φ.hom x.1) ((tensorLeft (CommAlgCat.of k (DualNumber k)) ⋙ G).map_id R)))
  map_comp f f' := GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext
    (congrArg (fun φ => φ.hom x.1)
      ((tensorLeft (CommAlgCat.of k (DualNumber k)) ⋙ G).map_comp f f')))

/-- The fibre `I_x = Z_G(x) = {g ∈ G(R) | Ad(g) x = x}` of the centralizer group scheme over
`x ∈ 𝔤(R)`: the `g` whose image under `R → k[ε] ⊗ R` commutes with `x` in `G(k[ε] ⊗ R)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, unnumbered, p. 29.
Catalogue: nt-con-centralizer-group-scheme. -/
def lieCentralizer {R : CommAlgCat.{u} k} (x : lieAlgebraPoints G R) : Subgroup (G.obj R) :=
  (Subgroup.centralizer {(x : G.obj (CommAlgCat.of k (DualNumber k) ⊗ R))}).comap
    (G.map ((λ_ R).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ R))).hom

/-- The centralizer group scheme `I` over `𝔤`, as a group functor on the points `(R, x ∈ 𝔤(R))`
of `𝔤`: `(R, x) ↦ I_x = Z_G(x)`. It is not flat over `𝔤` (`I_0 = G`).
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, unnumbered, p. 29.
Catalogue: nt-con-centralizer-group-scheme. -/
def centralizerGroupScheme : (lieAlgebraFunctor G ⋙ forget GrpCat).Elements ⥤ GrpCat.{u} where
  obj p := GrpCat.of (lieCentralizer G (p.2 : lieAlgebraPoints G p.1))
  map {p q} f := GrpCat.ofHom <| ((G.map f.1).hom.comp (Subgroup.subtype _)).codRestrict _
    fun g => by
      have hι : f.1 ≫ (λ_ q.1).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ q.1) =
          ((λ_ p.1).inv ≫ (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k k k) ▷ p.1)) ≫
            CommAlgCat.of k (DualNumber k) ◁ f.1 := by
        rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange,
          Category.assoc]
      have hg := congrArg (fun φ => (G.map φ).hom g.1) hι
      have hy : (lieAlgebraPoints G q.1).subtype q.2 =
          (G.map (CommAlgCat.of k (DualNumber k) ◁ f.1)).hom
            ((lieAlgebraPoints G p.1).subtype p.2) :=
        (congrArg (fun z : lieAlgebraPoints G q.1 => z.1) f.2).symm
      have hc := Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_comap.mp g.2)
      simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp,
        Function.comp_apply] at hg hc
      refine Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_singleton_iff.mpr ?_)
      simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply,
        Subgroup.coe_subtype] at hg ⊢
      rw [hg]
      have key := congrArg (G.map (CommAlgCat.of k (DualNumber k) ◁ f.1)).hom hc
      rw [map_mul, map_mul] at key
      convert key using 2 <;> exact hy
  map_id p := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext
    (congrArg (fun φ => φ.hom g.1) ((CategoryOfElements.π _ ⋙ G).map_id p)))
  map_comp f f' := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext
    (congrArg (fun φ => φ.hom g.1) ((CategoryOfElements.π _ ⋙ G).map_comp f f')))

/-- The regular centralizer `J = ε^* I` over `c`, for a section `ε : c → 𝔤` (Ngô: the Kostant
section): the group functor `(R, a ∈ c(R)) ↦ I_{ε(a)} = Z_G(ε(a))` on the points of `c`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, unnumbered (immediately after
the proof of Lemme 2.1.1), p. 30.
Catalogue: nt-def-regular-centralizer-group-scheme. -/
def regularCentralizer {c : CommAlgCat.{u} k ⥤ Type u}
    (ε : c ⟶ lieAlgebraFunctor G ⋙ forget GrpCat) : c.Elements ⥤ GrpCat.{u} :=
  CategoryOfElements.map ε ⋙ centralizerGroupScheme G

variable {C : Type u} [CommRing C] (A : Type u) [CommRing A] [Algebra C A]
  (T : CommAlgCat.{u} C ⥤ GrpCat.{u})

/-- The Weil restriction `Ω = Res_{t/c}(T × t)` along `t = Spec A → c = Spec C` of the base change
of a group scheme `T` over `c`: `Ω(R) = T(A ⊗_C R) = Hom_t(Spec R ×_c t, T × t)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered, p. 32.
Catalogue: nt-con-weil-restriction-of-scalars-6. -/
def weilRestriction : CommAlgCat.{u} C ⥤ GrpCat.{u} :=
  tensorLeft (CommAlgCat.of C A) ⋙ T

variable {W : Type*} [Group W] (ρ : W →* (A ≃ₐ[C] A)) (act : W →* Aut T)

/-- The diagonal action of `w ∈ W` on `Ω`, `f ↦ act(w)(T(ρ w ⊗ 1) f)`: `w` acting on `t` through
`ρ` and on `T` through `act`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered, p. 33.
Catalogue: nt-con-w-fixed-point-subscheme-j1-of. -/
def weylTwist (w : W) :
    tensorLeft (CommAlgCat.of C A) ⋙ T ⟶ tensorLeft (CommAlgCat.of C A) ⋙ T where
  app R := T.map (CommAlgCat.ofHom (ρ w).toAlgHom ▷ R) ≫ (act w).hom.app _
  naturality R S f := by
    change T.map (CommAlgCat.of C A ◁ f) ≫ T.map (CommAlgCat.ofHom (ρ w).toAlgHom ▷ S) ≫ _ =
      (T.map (CommAlgCat.ofHom (ρ w).toAlgHom ▷ R) ≫ _) ≫ T.map (CommAlgCat.of C A ◁ f)
    rw [← T.map_comp_assoc, whisker_exchange, T.map_comp_assoc, NatTrans.naturality,
      Category.assoc]

/-- The points `J¹(R) ⊆ Ω(R)`: the `W`-equivariant `f : Spec R ×_c t → T`, i.e. the fixed points
of the diagonal action of every `w ∈ W`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered, p. 33.
Catalogue: nt-con-w-fixed-point-subscheme-j1-of. -/
def jOnePoints (R : CommAlgCat.{u} C) : Subgroup ((tensorLeft (CommAlgCat.of C A) ⋙ T).obj R) :=
  ⨅ w, ((weylTwist A T ρ act w).app R).hom.eqLocus (MonoidHom.id _)

/-- `J¹`, the closed subgroup functor `R ↦ J¹(R)` of `W`-fixed points of `Ω = Res_{t/c}(T × t)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered, p. 33.
Catalogue: nt-con-w-fixed-point-subscheme-j1-of. -/
def jOne : CommAlgCat.{u} C ⥤ GrpCat.{u} where
  obj R := GrpCat.of (jOnePoints A T ρ act R)
  map {R S} f := GrpCat.ofHom <| (((tensorLeft (CommAlgCat.of C A) ⋙ T).map f).hom.comp
    (Subgroup.subtype _)).codRestrict _ fun g => Subgroup.mem_iInf.mpr fun w => by
      have hg : ((weylTwist A T ρ act w).app R).hom g.1 = g.1 := Subgroup.mem_iInf.mp g.2 w
      have h := congrArg (fun φ => φ.hom g.1) ((weylTwist A T ρ act w).naturality f)
      simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply, hg] at h
      exact h
  map_id R := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext
    (congrArg (fun φ => φ.hom g.1) ((tensorLeft (CommAlgCat.of C A) ⋙ T).map_id R)))
  map_comp f f' := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext
    (congrArg (fun φ => φ.hom g.1) ((tensorLeft (CommAlgCat.of C A) ⋙ T).map_comp f f')))

/-- Ngô's `J^♭ ⊆ J¹` (Donagi–Gaitsgory): the `f ∈ J¹(R)` such that `α(f(x)) ≠ -1` for every root
`α` (reflection `s α`, values `a α` at geometric points) and every geometric point
`x : A ⊗_C R → K` of `Spec R ×_c t` fixed by `s α`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, Définition 2.4.5, p. 35.
Catalogue: nt-def-ng-s-group-scheme-j-flat-donagi-gaitsgory-variant-of-the-reg. -/
def jFlat {Φ : Type*} (s : Φ → W) (a : Φ → ∀ K : CommAlgCat.{u} C, T.obj K →* Kˣ) :
    Subfunctor (jOne A T ρ act ⋙ forget GrpCat) where
  obj R := {f | ∀ (i : Φ) (K : Type u) [Field K] [IsAlgClosed K] [Algebra C K]
    (x : CommAlgCat.of C A ⊗ R ⟶ CommAlgCat.of C K),
    CommAlgCat.ofHom (ρ (s i)).toAlgHom ▷ R ≫ x = x →
      a i (CommAlgCat.of C K) ((T.map x).hom ((jOnePoints A T ρ act R).subtype f)) ≠ -1}
  map {R S} φ f hf := by
    intro i K _ _ _ x hx
    have h := hf i K (CommAlgCat.of C A ◁ φ ≫ x)
      (by rw [← Category.assoc, ← whisker_exchange, Category.assoc, hx])
    rw [T.map_comp, GrpCat.hom_comp] at h
    exact h

end AlgebraicGroup

namespace AlgebraicGeometry.Scheme

/-- The cameral cover `π_a : S̃_a = S ×_{a, c, π} t → S` of `a : S → c`: the base change of
`π : t → c` (Ngô: the `W`-torsor `t^rs → c^rs`, `a ∈ c^rs(S)`) along `a`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.4.1, unnumbered, p. 13.
Catalogue: nt-def-cameral-cover. -/
def cameralCover {S c t : Scheme.{u}} (π : t ⟶ c) (a : S ⟶ c) : Over S :=
  Over.mk (pullback.fst a π)

end AlgebraicGeometry.Scheme
