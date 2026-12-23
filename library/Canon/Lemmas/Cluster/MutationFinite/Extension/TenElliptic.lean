import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type elliptic `E₈` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value has an unbounded class.
-/

namespace Cluster.Quiv

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, -1]`. -/
def extTreeTenEllipticPart1 : ExtTree :=
  .branch
    (.big [1, 2, 5, 10] [1, 2] 3 0)
    (.big [1, 2, 3, 4, 5, 10] [1, 2, 3, 4] 5 0)
    (.branch
      (.big [5, 6, 10] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 10] [1] 2 0)
        (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 10] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 2, 3, 4, 5, 6, 10] [3, 5, 6, 2, 4, 1] 6 0)
            (.big [0, 2, 3, 4, 5, 6, 10] [5, 3, 6, 4, 1, 2] 6 0)
            (.big [0, 2, 3, 4, 5, 6, 10] [3, 5, 6, 1, 4, 2] 6 0)
            (.big [6, 9, 10] [2, 1] 2 0))
          (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 10] [1, 3] 2 0))
        (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
        (.big [6, 7, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 10] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
            (.big [1, 2, 3, 4, 7, 8, 10] [5, 4, 3, 2, 1, 6, 0] 6 4)
            (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 8, 10] [4, 3, 2, 5, 0, 1, 5] 4 1)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 3, 4, 5, 9, 10] [5, 2, 1, 4, 6, 0, 3, 6] 5 3)
            (.big [1, 2, 3, 4, 5, 8, 10] [4, 5, 3, 1, 2, 0, 6] 4 0)
            (.big [0, 1, 2, 3, 4, 9, 10] [2, 3, 0, 4, 6, 1] 6 5)
            (.big [4, 9, 10] [2, 1] 2 0))
          (.branch
            (.big [2, 9, 10] [0, 2, 1] 2 0)
            (.big [0, 1, 2, 3, 4, 8, 10] [2, 3, 0, 4, 6, 1] 6 5)
            (.big [1, 2, 3, 4, 5, 8, 10] [2, 3, 6, 4, 0, 5, 1] 6 0)
            (.big [4, 8, 9, 10] [1, 3, 2] 3 0)
            (.big [8, 9, 10] [0] 2 1))
          (.big [4, 8, 10] [2, 1] 2 0))
        (.branch
          (.big [2, 8, 10] [0, 2, 1] 2 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [2, 8, 9, 10] [0, 2, 3, 1] 3 0)
            (.big [1, 2, 3, 4, 5, 6, 7, 10] [5, 3, 7, 2, 1, 4] 6 0)
            (.big [4, 8, 9, 10] [1, 2, 3, 1] 3 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 5, 6, 7, 8, 10] [6, 2, 3, 1, 4, 0] 5 4)
            (.big [1, 2, 4, 5, 6, 7, 8, 10] [4, 7, 1, 5, 2, 3, 0] 6 5)
            (.big [4, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
            (.big [7, 8, 9, 10] [0, 1] 3 2))
          (.big [4, 7, 8, 10] [1, 3, 2] 3 0)
          (.big [7, 8, 10] [0] 2 1))
        (.big [4, 7, 10] [2, 1] 2 0))
      (.branch
        (.big [2, 7, 10] [0, 2, 1] 2 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [2, 7, 8, 10] [0, 2, 3, 1] 3 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [1, 2, 3, 4, 5, 6, 10] [4, 2, 3, 6, 1] 5 0)
            (.big [1, 2, 3, 4, 5, 6, 10] [6, 4, 1, 2, 3] 5 0)
            (.big [4, 7, 8, 9, 10] [4, 2, 1, 3, 1] 3 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [4, 7, 8, 10] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 5, 6, 10] [1, 6, 2, 4, 3] 5 0)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 5, 6, 7, 10] [2, 1, 5, 3, 0] 4 3)
            (.big [1, 2, 5, 6, 7, 10] [1, 5, 3, 0, 4, 2] 3 0)
            (.big [4, 6, 7, 8, 9, 10] [1, 3, 2, 5, 4] 5 0)
            (.big [4, 9, 10] [2, 1] 2 0))
          (.big [4, 6, 7, 8, 10] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 10] [0, 1] 3 2))
        (.big [4, 6, 7, 10] [1, 3, 2] 3 0)
        (.big [6, 7, 10] [0] 2 1))
      (.big [4, 6, 10] [2, 1] 2 0))
    (.big [1, 2, 3, 4, 5, 10] [1, 2, 3, 5] 4 0)
    (.big [1, 2, 5, 10] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, -1]` is correct. -/
theorem check_extTreeTenEllipticPart1 :
    extTreeTenEllipticPart1.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, -1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0]`. -/
def extTreeTenEllipticPart2 : ExtTree :=
  .branch
    (.big [1, 2, 5, 10] [1, 2] 3 0)
    (.big [1, 2, 3, 5, 10] [1, 2, 3, 0, 4] 2 0)
    (.branch
      (.big [5, 6, 10] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 10] [1] 2 0)
        (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 10] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [5, 6, 7, 8, 9, 10] [1, 3, 5, 4, 2, 1] 2 0)
            (.big [1, 2, 3, 5, 6, 7, 10] [4, 1, 5, 2, 3, 6, 0] 6 4)
            (.big [1, 2, 5, 6, 7, 8, 9, 10] [5, 3, 7, 2, 1, 4] 6 0)
            (.big [6, 9, 10] [2, 1] 2 0))
          (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 10] [1, 3] 2 0))
        (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
        (.big [6, 7, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 10] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
            (.big [1, 2, 3, 5, 6, 7, 8, 10] [5, 1, 3, 2, 6, 4, 0, 7] 2 0)
            (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 5, 6, 7, 8, 10] [6, 3, 1, 5, 4, 2, 0, 7] 2 0)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] [3, 6, 8, 0, 4, 7, 2, 5, 0, 9] 1 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 10] [3, 7, 5, 2, 6, 1, 8, 9, 0, 4, 6, 3, 1] 9 6)
            (.big [1, 2, 3, 5, 6, 7, 8, 9, 10] [6, 4, 8, 1, 3, 2, 5, 0, 7] 2 0)
            (.big [2, 9, 10] [2, 1] 2 0))
          (.branch
            (.big [2, 9, 10] [0, 2, 1] 2 0)
            (.big [0, 1, 2, 3, 5, 6, 7, 8, 10] [6, 2, 4, 0, 8, 5, 3, 1, 7] 3 1)
            (.big [1, 2, 5, 6, 7, 8, 9, 10] [5, 3, 2, 7, 4, 1, 0, 6, 0] 6 5)
            (.big [2, 8, 9, 10] [1, 3, 2] 3 0)
            (.big [8, 9, 10] [0] 2 1))
          (.big [2, 8, 10] [2, 1] 2 0))
        (.branch
          (.big [2, 8, 10] [0, 2, 1] 2 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [2, 8, 9, 10] [0, 2, 3, 1] 3 0)
            (.big [0, 1, 2, 3, 5, 6, 7, 10] [5, 1, 2, 3, 7, 0, 4, 6, 3] 6 0)
            (.big [2, 8, 9, 10] [1, 2, 3, 1] 3 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 5, 6, 7, 8, 10] [6, 3, 2, 4, 0, 1, 4] 5 1)
            (.big [1, 2, 3, 5, 6, 7, 8, 10] [5, 3, 1, 7, 4, 2, 0, 6] 2 0)
            (.big [2, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
            (.big [7, 8, 9, 10] [0, 1] 3 2))
          (.big [2, 7, 8, 10] [1, 3, 2] 3 0)
          (.big [7, 8, 10] [0] 2 1))
        (.big [2, 7, 10] [2, 1] 2 0))
      (.branch
        (.big [2, 7, 10] [0, 2, 1] 2 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [2, 7, 8, 10] [0, 2, 3, 1] 3 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [2, 7, 8, 9, 10] [2, 3, 1, 4, 1] 4 0)
            (.big [1, 2, 3, 5, 6, 8, 10] [5, 3, 1, 2, 6, 0, 4] 2 0)
            (.big [2, 7, 8, 9, 10] [4, 2, 0, 1, 3] 4 1)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [2, 7, 8, 10] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 5, 6, 7, 10] [5, 1, 3, 0, 2, 3] 4 2)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 5, 6, 7, 10] [5, 2, 1, 3, 0] 4 3)
            (.big [1, 2, 5, 6, 7, 8, 10] [3, 6, 1, 2, 4, 0] 5 4)
            (.big [1, 2, 5, 6, 7, 10] [5, 2, 1, 3, 0] 4 3)
            (.big [2, 9, 10] [2, 1] 2 0))
          (.big [2, 6, 7, 8, 10] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 10] [0, 1] 3 2))
        (.big [2, 6, 7, 10] [1, 3, 2] 3 0)
        (.big [6, 7, 10] [0] 2 1))
      (.big [2, 6, 10] [2, 1] 2 0))
    (.big [1, 2, 3, 5, 10] [1, 2, 4, 0, 3] 2 0)
    (.big [1, 2, 5, 10] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 0]` is correct. -/
theorem check_extTreeTenEllipticPart2 :
    extTreeTenEllipticPart2.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, -1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 1]`. -/
def extTreeTenEllipticPart3 : ExtTree :=
  .branch
    (.big [1, 2, 5, 10] [1, 2] 3 0)
    (.big [1, 2, 3, 4, 5, 10] [1, 2, 4, 5] 3 0)
    (.branch
      (.big [5, 6, 10] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 10] [1] 2 0)
        (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 10] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 3, 4, 5, 6, 9, 10] [6, 4, 7, 5, 1, 2] 3 0)
            (.big [1, 2, 3, 4, 5, 6, 10] [5, 6, 4, 1, 2] 3 0)
            (.big [1, 2, 3, 4, 5, 6, 10] [4, 6, 5, 1, 2] 3 0)
            (.big [6, 9, 10] [2, 1] 2 0))
          (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 10] [1, 3] 2 0))
        (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
        (.big [6, 7, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 10] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
            (.big [1, 2, 3, 4, 7, 10] [5, 1, 4, 2, 3, 0] 4 3)
            (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 8, 10] [5, 2, 4, 1, 3, 0] 4 3)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 3, 4, 5, 10] [5, 2, 1, 3, 0, 3] 4 0)
            (.big [1, 2, 3, 4, 5, 8, 10] [2, 4, 1, 5, 6, 0, 3] 4 0)
            (.big [1, 2, 3, 4, 5, 10] [2, 1, 5, 0, 4, 3, 0] 5 3)
            (.big [2, 9, 10] [2, 1] 2 0))
          (.branch
            (.big [4, 9, 10] [2, 1] 2 0)
            (.big [1, 2, 3, 4, 6, 8, 10] [6, 1, 4, 2, 3, 0, 3] 5 0)
            (.big [1, 2, 3, 4, 8, 10] [5, 2, 4, 3, 1, 3, 0] 5 1)
            (.big [2, 8, 9, 10] [1, 3, 2] 3 0)
            (.big [8, 9, 10] [0] 2 1))
          (.big [2, 8, 10] [2, 1] 2 0))
        (.branch
          (.big [4, 8, 10] [2, 1] 2 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [4, 8, 9, 10] [2, 3, 1] 3 0)
            (.big [1, 2, 3, 4, 7, 10] [2, 5, 3, 0, 1, 3] 4 1)
            (.big [2, 8, 9, 10] [1, 2, 3, 1] 3 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 3, 4, 7, 10] [5, 1, 2, 4, 0, 3] 4 0)
            (.big [1, 2, 3, 4, 7, 8, 10] [2, 4, 6, 1, 5, 0, 3] 5 0)
            (.big [2, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
            (.big [7, 8, 9, 10] [0, 1] 3 2))
          (.big [2, 7, 8, 10] [1, 3, 2] 3 0)
          (.big [7, 8, 10] [0] 2 1))
        (.big [2, 7, 10] [2, 1] 2 0))
      (.branch
        (.big [4, 7, 10] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [4, 7, 8, 10] [2, 3, 1] 3 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [4, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
            (.big [1, 2, 3, 4, 6, 10] [2, 5, 1, 3, 0, 3] 4 0)
            (.big [2, 7, 8, 9, 10] [4, 2, 0, 1, 3] 4 1)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [2, 7, 8, 10] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [0, 1, 2, 5, 6, 7, 10] [2, 6, 3, 0, 4, 1] 5 4)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 5, 6, 7, 10] [5, 2, 1, 3, 0] 4 3)
            (.big [1, 2, 3, 4, 5, 6, 10] [6, 2, 5, 3, 4, 1] 6 0)
            (.big [1, 2, 5, 6, 7, 8, 9, 10] [7, 3, 1, 4, 5, 2] 6 0)
            (.big [2, 9, 10] [2, 1] 2 0))
          (.big [2, 6, 7, 8, 10] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 10] [0, 1] 3 2))
        (.big [2, 6, 7, 10] [1, 3, 2] 3 0)
        (.big [6, 7, 10] [0] 2 1))
      (.big [2, 6, 10] [2, 1] 2 0))
    (.big [1, 2, 3, 4, 5, 10] [1, 2, 0, 3, 4] 5 0)
    (.big [1, 2, 5, 10] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0, 1]` is correct. -/
theorem check_extTreeTenEllipticPart3 :
    extTreeTenEllipticPart3.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, -1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0]`. -/
def extTreeTenEllipticPart4 : ExtTree :=
  .branch
    (.big [3, 4, 10] [1, 2] 1 0)
    extTreeTenEllipticPart1
    extTreeTenEllipticPart2
    extTreeTenEllipticPart3
    (.big [2, 4, 10] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 0]` is correct. -/
theorem check_extTreeTenEllipticPart4 :
    extTreeTenEllipticPart4.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, -1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart1
    check_extTreeTenEllipticPart2
    check_extTreeTenEllipticPart3
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 1]`. -/
def extTreeTenEllipticPart5 : ExtTree :=
  .branch
    (.big [2, 4, 10] [0, 2, 1] 2 0)
    (.branch
      (.big [1, 2, 5, 10] [1, 2] 3 0)
      (.big [1, 2, 3, 5, 10] [1, 3, 4] 2 0)
      (.branch
        (.big [5, 6, 10] [1, 2] 1 0)
        (.big [1, 2, 3, 5, 6, 10] [1, 3, 4, 5] 2 0)
        (.branch
          (.big [6, 7, 10] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 10] [1] 2 0)
            (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
            (.branch
              (.big [7, 8, 9, 10] [1, 2] 3 0)
              (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
              (.big [1, 2, 3, 7, 10] [1, 4, 3, 2, 0] 3 2)
              (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
              (.big [7, 8, 9, 10] [1, 3] 2 0))
            (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
            (.big [7, 8, 10] [2] 1 0))
          (.branch
            (.big [7, 8, 10] [1, 2] 1 0)
            (.branch
              (.big [8, 9, 10] [1] 2 0)
              (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
              (.big [1, 2, 3, 8, 10] [1, 4, 3, 2, 0] 3 2)
              (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
              (.big [8, 9, 10] [2] 1 0))
            (.branch
              (.big [8, 9, 10] [1, 2] 1 0)
              (.big [1, 2, 3, 9, 10] [4, 3, 1, 2, 0] 3 2)
              (.big [0, 1, 2, 3, 5, 10] [2, 5, 4, 3, 1] 3 0)
              (.big [0, 2, 3, 9, 10] [4, 3, 2, 1, 0] 3 1)
              (.big [4, 9, 10] [2, 1] 2 0))
            (.branch
              (.big [3, 9, 10] [2, 1] 2 0)
              (.big [0, 2, 3, 9, 10] [4, 3, 2, 1, 0] 4 1)
              (.big [1, 2, 3, 8, 10] [4, 1, 3, 2, 0] 2 1)
              (.big [4, 8, 9, 10] [1, 3, 2] 3 0)
              (.big [8, 9, 10] [0] 2 1))
            (.big [4, 8, 10] [2, 1] 2 0))
          (.branch
            (.big [3, 8, 10] [2, 1] 2 0)
            (.branch
              (.big [8, 9, 10] [1] 2 0)
              (.big [3, 8, 9, 10] [2, 3, 1] 3 0)
              (.big [1, 2, 3, 7, 10] [4, 2, 0, 1, 2] 3 1)
              (.big [4, 8, 9, 10] [1, 2, 3, 1] 3 0)
              (.big [8, 9, 10] [2] 1 0))
            (.branch
              (.big [8, 9, 10] [1, 2] 1 0)
              (.big [1, 2, 3, 7, 10] [1, 4, 2, 0, 3] 4 2)
              (.big [0, 2, 3, 7, 10] [2, 4, 3, 0, 1] 4 0)
              (.big [4, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
              (.big [7, 8, 9, 10] [0, 1] 3 2))
            (.big [4, 7, 8, 10] [1, 3, 2] 3 0)
            (.big [7, 8, 10] [0] 2 1))
          (.big [4, 7, 10] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 10] [2, 1] 2 0)
          (.branch
            (.big [7, 8, 10] [1] 2 0)
            (.big [3, 7, 8, 10] [2, 3, 1] 3 0)
            (.branch
              (.big [7, 8, 9, 10] [1, 2] 3 0)
              (.big [3, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
              (.big [1, 2, 3, 6, 10] [4, 1, 2, 3, 0] 2 1)
              (.big [2, 7, 8, 9, 10] [4, 2, 0, 3, 1] 3 0)
              (.big [7, 8, 9, 10] [1, 3] 2 0))
            (.big [4, 7, 8, 10] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 10] [2] 1 0))
          (.branch
            (.big [7, 8, 10] [1, 2] 1 0)
            (.branch
              (.big [8, 9, 10] [1] 2 0)
              (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
              (.big [0, 2, 3, 5, 6, 10] [3, 0, 5, 4, 2] 3 1)
              (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
              (.big [8, 9, 10] [2] 1 0))
            (.branch
              (.big [8, 9, 10] [1, 2] 1 0)
              (.big [0, 2, 3, 6, 9, 10] [5, 3, 2, 1, 4] 3 0)
              (.big [1, 2, 3, 5, 6, 10] [5, 4, 2, 1, 3] 5 0)
              (.big [0, 2, 3, 6, 10] [2, 4, 3, 1, 0] 3 1)
              (.big [4, 9, 10] [2, 1] 2 0))
            (.big [4, 6, 7, 8, 10] [1, 2, 4, 3] 4 0)
            (.big [6, 7, 8, 10] [0, 1] 3 2))
          (.big [4, 6, 7, 10] [1, 3, 2] 3 0)
          (.big [6, 7, 10] [0] 2 1))
        (.big [4, 6, 10] [2, 1] 2 0))
      (.big [0, 2, 3, 5, 10] [2, 3, 4] 1 0)
      (.big [1, 2, 5, 10] [1, 3] 2 0))
    (.big [1, 2, 3, 4, 10] [1, 4, 2, 0] 3 2)
    (.big [1, 2, 3, 4, 10] [1, 2, 4] 3 0)
    (.big [3, 4, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1, 1]` is correct. -/
theorem check_extTreeTenEllipticPart5 :
    extTreeTenEllipticPart5.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]`. -/
def extTreeTenEllipticPart6 : ExtTree :=
  .branch
    (.big [1, 2, 3, 10] [1, 2] 3 0)
    (.branch
      (.big [3, 4, 10] [1] 2 0)
      (.big [1, 2, 3, 4, 10] [1, 2, 3] 4 0)
      (.big [1, 2, 3, 4, 10] [1, 2, 3, 0, 4] 3 0)
      (.big [1, 2, 3, 4, 10] [1, 2, 4] 3 0)
      (.big [3, 4, 10] [2] 1 0))
    extTreeTenEllipticPart4
    extTreeTenEllipticPart5
    (.big [1, 2, 3, 10] [1, 3] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, -1]` is correct. -/
theorem check_extTreeTenEllipticPart6 :
    extTreeTenEllipticPart6.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeTenEllipticPart4
    check_extTreeTenEllipticPart5
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]`. -/
def extTreeTenEllipticPart7 : ExtTree :=
  .branch
    (.big [3, 4, 10] [1] 2 0)
    (.big [1, 3, 4, 10] [2, 1, 3] 1 0)
    (.branch
      (.big [1, 3, 5, 10] [1, 2] 3 0)
      (.big [1, 2, 3, 5, 10] [1, 2, 3, 0, 4] 1 0)
      (.branch
        (.big [5, 6, 10] [1, 2] 1 0)
        (.branch
          (.big [6, 7, 10] [1] 2 0)
          (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [6, 7, 8, 10] [1, 2] 3 0)
            (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
            (.branch
              (.big [8, 9, 10] [1, 2] 1 0)
              (.big [1, 3, 5, 6, 7, 10] [3, 1, 5, 0, 2, 5] 4 2)
              (.big [1, 2, 3, 5, 6, 10] [4, 1, 2, 3, 0, 5] 1 0)
              (.big [1, 5, 6, 7, 8, 9, 10] [3, 1, 6, 4, 2, 5] 2 0)
              (.big [6, 9, 10] [2, 1] 2 0))
            (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
            (.big [6, 7, 8, 10] [1, 3] 2 0))
          (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
          (.big [6, 7, 10] [2] 1 0))
        (.branch
          (.big [6, 7, 10] [1, 2] 1 0)
          (.branch
            (.big [7, 8, 10] [1] 2 0)
            (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
            (.branch
              (.big [7, 8, 9, 10] [1, 2] 3 0)
              (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
              (.big [1, 3, 5, 6, 7, 8, 10] [4, 1, 3, 2, 5, 0, 6] 5 0)
              (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
              (.big [7, 8, 9, 10] [1, 3] 2 0))
            (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
            (.big [7, 8, 10] [2] 1 0))
          (.branch
            (.big [7, 8, 10] [1, 2] 1 0)
            (.branch
              (.big [8, 9, 10] [1] 2 0)
              (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
              (.big [1, 3, 4, 5, 6, 7, 8, 10] [6, 1, 4, 3, 5, 2, 0, 7] 2 0)
              (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
              (.big [8, 9, 10] [2] 1 0))
            (.branch
              (.big [8, 9, 10] [1, 2] 1 0)
              (.big [0, 1, 3, 4, 7, 9, 10] [5, 3, 2, 4, 1, 6, 0, 6, 3] 5 0)
              (.big [0, 1, 2, 3, 4, 5, 6, 7, 10] [7, 2, 3, 5, 1, 8, 5, 4, 2, 6, 0, 5, 1] 8 2)
              (.big [0, 1, 3, 4, 7, 9, 10] [6, 4, 2, 5, 1, 0, 3, 6] 3 2)
              (.big [3, 9, 10] [2, 1] 2 0))
            (.branch
              (.big [3, 9, 10] [0, 2, 1] 2 0)
              (.big [0, 1, 3, 4, 7, 9, 10] [4, 2, 3, 6, 1, 5, 2, 0] 5 2)
              (.big [0, 1, 3, 4, 7, 8, 10] [6, 2, 5, 1, 4, 0, 3, 6] 3 2)
              (.big [3, 8, 9, 10] [1, 3, 2] 3 0)
              (.big [8, 9, 10] [0] 2 1))
            (.big [3, 8, 10] [2, 1] 2 0))
          (.branch
            (.big [3, 8, 10] [0, 2, 1] 2 0)
            (.branch
              (.big [8, 9, 10] [1] 2 0)
              (.big [3, 8, 9, 10] [0, 2, 3, 1] 3 0)
              (.big [1, 2, 3, 5, 6, 7, 10] [4, 2, 1, 3, 6, 0, 5] 1 0)
              (.big [3, 8, 9, 10] [1, 2, 3, 1] 3 0)
              (.big [8, 9, 10] [2] 1 0))
            (.branch
              (.big [8, 9, 10] [1, 2] 1 0)
              (.big [1, 3, 5, 6, 7, 8, 10] [6, 1, 3, 2, 4, 0] 5 4)
              (.big [1, 3, 5, 6, 7, 8, 10] [1, 4, 3, 6, 2, 0, 5, 0] 5 4)
              (.big [3, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
              (.big [7, 8, 9, 10] [0, 1] 3 2))
            (.big [3, 7, 8, 10] [1, 3, 2] 3 0)
            (.big [7, 8, 10] [0] 2 1))
          (.big [3, 7, 10] [2, 1] 2 0))
        (.branch
          (.big [3, 7, 10] [0, 2, 1] 2 0)
          (.branch
            (.big [7, 8, 10] [1] 2 0)
            (.big [3, 7, 8, 10] [0, 2, 3, 1] 3 0)
            (.branch
              (.big [7, 8, 9, 10] [1, 2] 3 0)
              (.big [3, 7, 8, 9, 10] [3, 1, 4, 0, 2, 1] 4 2)
              (.big [0, 1, 3, 4, 7, 10] [2, 5, 3, 1, 4, 2, 0] 4 2)
              (.big [3, 7, 8, 9, 10] [4, 2, 1, 0, 3] 4 1)
              (.big [7, 8, 9, 10] [1, 3] 2 0))
            (.big [3, 7, 8, 10] [1, 2, 3, 1] 3 0)
            (.big [7, 8, 10] [2] 1 0))
          (.branch
            (.big [7, 8, 10] [1, 2] 1 0)
            (.branch
              (.big [8, 9, 10] [1] 2 0)
              (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
              (.big [1, 3, 5, 6, 7, 10] [5, 1, 2, 3, 0] 4 3)
              (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
              (.big [8, 9, 10] [2] 1 0))
            (.branch
              (.big [8, 9, 10] [1, 2] 1 0)
              (.big [1, 3, 5, 6, 7, 10] [5, 1, 2, 3, 0] 4 3)
              (.big [1, 3, 5, 6, 7, 8, 10] [3, 2, 6, 1, 4, 0] 5 4)
              (.big [1, 3, 5, 6, 7, 10] [5, 2, 1, 3, 0] 4 3)
              (.big [3, 9, 10] [2, 1] 2 0))
            (.big [3, 6, 7, 8, 10] [1, 2, 4, 3] 4 0)
            (.big [6, 7, 8, 10] [0, 1] 3 2))
          (.big [3, 6, 7, 10] [1, 3, 2] 3 0)
          (.big [6, 7, 10] [0] 2 1))
        (.big [3, 6, 10] [2, 1] 2 0))
      (.big [1, 2, 3, 5, 10] [1, 2, 4, 0, 3] 1 0)
      (.big [1, 3, 5, 10] [1, 3] 2 0))
    (.big [1, 3, 4, 10] [3, 1, 2] 1 0)
    (.big [3, 4, 10] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, -1]` is correct. -/
theorem check_extTreeTenEllipticPart7 :
    extTreeTenEllipticPart7.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1, -1]`. -/
def extTreeTenEllipticPart8 : ExtTree :=
  .branch
    (.big [5, 6, 10] [1] 2 0)
    (.big [1, 5, 6, 10] [2, 1, 3] 1 0)
    (.branch
      (.big [5, 6, 7, 10] [1, 2] 3 0)
      (.big [1, 5, 6, 7, 10] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [1, 5, 6, 7, 8, 10] [4, 2, 1, 5, 3, 0] 5 1)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [1, 3, 4, 5, 9, 10] [3, 2, 1, 4, 5, 0] 5 4)
          (.big [1, 3, 4, 5, 6, 10] [2, 4, 3, 1, 0, 5, 0] 5 4)
          (.big [1, 5, 6, 7, 8, 9, 10] [4, 6, 2, 3, 1, 5] 1 0)
          (.big [5, 9, 10] [2, 1] 2 0))
        (.branch
          (.big [4, 9, 10] [0, 2, 1] 2 0)
          (.big [0, 1, 5, 6, 7, 8, 10] [3, 2, 6, 4, 1, 5] 1 0)
          (.big [0, 1, 5, 6, 7, 8, 10] [6, 2, 5, 3, 1, 4] 2 0)
          (.big [5, 8, 9, 10] [1, 3, 2] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [5, 8, 10] [2, 1] 2 0))
      (.big [1, 5, 6, 7, 10] [2, 4, 1, 3] 1 0)
      (.big [5, 6, 7, 10] [1, 3] 2 0))
    (.big [1, 5, 6, 10] [3, 1, 2] 1 0)
    (.big [5, 6, 10] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1, -1]` is correct. -/
theorem check_extTreeTenEllipticPart8 :
    extTreeTenEllipticPart8.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, -1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1, 0]`. -/
def extTreeTenEllipticPart9 : ExtTree :=
  .branch
    (.big [5, 6, 10] [1, 2] 1 0)
    (.branch
      (.big [6, 7, 10] [1] 2 0)
      (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
      (.branch
        (.big [6, 7, 8, 10] [1, 2] 3 0)
        (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [5, 6, 7, 8, 9, 10] [1, 3, 5, 4, 2, 1] 2 0)
          (.big [1, 3, 4, 5, 6, 7, 8, 10] [4, 6, 2, 3, 1, 7, 0, 7] 5 0)
          (.big [1, 5, 6, 7, 8, 9, 10] [3, 2, 6, 4, 1, 5] 1 0)
          (.big [6, 9, 10] [2, 1] 2 0))
        (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 10] [1, 3] 2 0))
      (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
      (.big [6, 7, 10] [2] 1 0))
    (.branch
      (.big [6, 7, 10] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 10] [1] 2 0)
        (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [7, 8, 9, 10] [1, 2] 3 0)
          (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
          (.big [1, 3, 4, 5, 6, 7, 8, 10] [5, 2, 3, 4, 7, 6, 0, 4, 1] 7 0)
          (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
          (.big [7, 8, 9, 10] [1, 3] 2 0))
        (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
        (.big [7, 8, 10] [2] 1 0))
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8, 10] [7, 3, 5, 4, 2, 1, 6, 0, 8] 1 0)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [4, 6, 8, 3, 1, 2, 7, 5, 0, 9] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [2, 5, 1, 0, 3, 8, 6, 1, 4, 7, 0, 9, 2, 1, 4, 6, 10, 3, 9, 2, 9] 8 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 4, 8, 5, 7, 10, 5, 9, 2, 0, 1, 3] 9 7)
          (.big [4, 9, 10] [2, 1] 2 0))
        (.branch
          (.big [4, 9, 10] [0, 2, 1] 2 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8, 10] [3, 6, 4, 5, 8, 1, 0, 2, 7, 1] 7 0)
          (.big [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] [0, 4, 7, 3, 2, 1, 6, 9, 5, 0, 8] 1 0)
          (.big [4, 8, 9, 10] [1, 3, 2] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [4, 8, 10] [2, 1] 2 0))
      (.branch
        (.big [4, 8, 10] [0, 2, 1] 2 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [4, 8, 9, 10] [0, 2, 3, 1] 3 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 10] [3, 5, 7, 2, 4, 0, 6, 0, 6] 1 0)
          (.big [4, 8, 9, 10] [1, 2, 3, 1] 3 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [1, 3, 4, 5, 6, 7, 9, 10] [7, 4, 2, 6, 1, 5, 3, 0, 5] 6 3)
          (.big [1, 3, 4, 5, 6, 7, 8, 9, 10] [5, 2, 4, 8, 1, 6, 0, 3, 6] 7 3)
          (.big [4, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
          (.big [7, 8, 9, 10] [0, 1] 3 2))
        (.big [4, 7, 8, 10] [1, 3, 2] 3 0)
        (.big [7, 8, 10] [0] 2 1))
      (.big [4, 7, 10] [2, 1] 2 0))
    (.branch
      (.big [4, 7, 10] [0, 2, 1] 2 0)
      (.branch
        (.big [7, 8, 10] [1] 2 0)
        (.big [4, 7, 8, 10] [0, 2, 3, 1] 3 0)
        (.branch
          (.big [7, 8, 9, 10] [1, 2] 3 0)
          (.big [4, 7, 8, 9, 10] [2, 0, 3, 4, 1] 4 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 8, 10] [1, 7, 4, 3, 5, 2, 8, 0, 6] 2 0)
          (.big [4, 7, 8, 9, 10] [4, 2, 0, 3, 1] 3 0)
          (.big [7, 8, 9, 10] [1, 3] 2 0))
        (.big [4, 7, 8, 10] [1, 2, 3, 1] 3 0)
        (.big [7, 8, 10] [2] 1 0))
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [1, 3, 4, 5, 6, 7, 10] [6, 1, 3, 2, 4, 0] 5 4)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [1, 3, 4, 5, 6, 7, 8, 10] [7, 5, 2, 3, 1, 4, 0] 6 4)
          (.big [1, 2, 3, 4, 5, 6, 7, 10] [1, 2, 3, 7, 5, 4, 0, 6] 5 0)
          (.big [3, 4, 6, 7, 8, 9, 10] [2, 6, 3, 4, 1, 5] 1 0)
          (.big [4, 9, 10] [2, 1] 2 0))
        (.big [4, 6, 7, 8, 10] [1, 2, 4, 3] 4 0)
        (.big [6, 7, 8, 10] [0, 1] 3 2))
      (.big [4, 6, 7, 10] [1, 3, 2] 3 0)
      (.big [6, 7, 10] [0] 2 1))
    (.big [4, 6, 10] [2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1, 0]` is correct. -/
theorem check_extTreeTenEllipticPart9 :
    extTreeTenEllipticPart9.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, -1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1, 1]`. -/
def extTreeTenEllipticPart10 : ExtTree :=
  .branch
    (.big [4, 6, 10] [0, 2, 1] 2 0)
    (.branch
      (.big [6, 7, 10] [1] 2 0)
      (.big [4, 6, 7, 10] [0, 2, 3, 1] 3 0)
      (.branch
        (.big [6, 7, 8, 10] [1, 2] 3 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [6, 7, 8, 9, 10] [1, 2, 3] 4 0)
          (.big [6, 7, 8, 9, 10] [2, 4, 0, 1, 4] 3 1)
          (.big [6, 7, 8, 9, 10] [1, 2, 4] 3 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 7, 10] [4, 7, 6, 3, 5, 1, 2] 5 0)
          (.big [0, 1, 2, 3, 4, 5, 8, 10] [6, 4, 5, 7, 3, 2, 0] 3 1)
          (.big [4, 6, 7, 8, 9, 10] [5, 2, 3, 1, 0, 4] 5 1)
          (.big [6, 9, 10] [2, 1] 2 0))
        (.branch
          (.big [5, 9, 10] [2, 1] 2 0)
          (.big [4, 6, 7, 8, 10] [4, 2, 1, 0, 3] 4 1)
          (.big [6, 7, 8, 9, 10] [1, 4, 2, 0] 3 2)
          (.big [6, 7, 8, 9, 10] [1, 2, 4] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [6, 7, 8, 10] [1, 3] 2 0))
      (.big [4, 6, 7, 10] [1, 2, 3, 1] 3 0)
      (.big [6, 7, 10] [2] 1 0))
    (.branch
      (.big [6, 7, 10] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 10] [1] 2 0)
        (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [7, 8, 9, 10] [1, 2] 3 0)
          (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
          (.big [1, 3, 4, 5, 6, 10] [1, 5, 3, 0, 2, 3] 4 2)
          (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
          (.big [7, 8, 9, 10] [1, 3] 2 0))
        (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
        (.big [7, 8, 10] [2] 1 0))
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [1, 3, 4, 5, 6, 10] [2, 1, 5, 3, 0] 4 3)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [0, 1, 3, 4, 5, 6, 10] [4, 6, 5, 0, 1, 3] 6 2)
          (.big [0, 1, 5, 6, 7, 10] [2, 0, 1, 3, 5] 4 3)
          (.big [0, 1, 3, 4, 5, 6, 10] [6, 4, 3, 5, 2, 1] 5 0)
          (.big [4, 9, 10] [2, 1] 2 0))
        (.branch
          (.big [5, 9, 10] [2, 1] 2 0)
          (.big [4, 5, 6, 7, 8, 10] [1, 3, 2, 5, 4] 5 0)
          (.big [5, 6, 7, 8, 9, 10] [0, 2, 1, 3, 5] 4 3)
          (.big [4, 8, 9, 10] [1, 3, 2] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [4, 8, 10] [2, 1] 2 0))
      (.big [0, 1, 5, 6, 7, 10] [2, 0, 1, 3] 5 4)
      (.big [5, 6, 7, 10] [0, 1] 3 2))
    (.big [0, 1, 5, 6, 10] [2, 0, 1] 4 3)
    (.big [5, 6, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1, 1]` is correct. -/
theorem check_extTreeTenEllipticPart10 :
    extTreeTenEllipticPart10.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, -1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]`. -/
def extTreeTenEllipticPart11 : ExtTree :=
  .branch
    (.big [1, 5, 10] [1, 2] 1 0)
    extTreeTenEllipticPart8
    extTreeTenEllipticPart9
    extTreeTenEllipticPart10
    (.big [0, 5, 10] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeTenEllipticPart11 :
    extTreeTenEllipticPart11.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, -1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart8
    check_extTreeTenEllipticPart9
    check_extTreeTenEllipticPart10
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, -1]`. -/
def extTreeTenEllipticPart12 : ExtTree :=
  .branch
    (.big [5, 6, 10] [1] 2 0)
    (.big [1, 5, 6, 10] [2, 1, 3] 1 0)
    (.branch
      (.big [5, 6, 7, 10] [1, 2] 3 0)
      (.big [1, 5, 6, 7, 10] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [1, 5, 6, 7, 8, 10] [4, 2, 1, 3, 5, 0] 5 1)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [1, 5, 6, 7, 8, 9, 10] [5, 1, 3, 4, 6, 0, 2] 6 1)
          (.big [0, 1, 5, 6, 7, 8, 10] [3, 2, 5, 4, 1, 0, 6, 3] 6 2)
          (.big [1, 5, 6, 7, 8, 9, 10] [6, 4, 2, 3, 1, 5] 1 0)
          (.big [5, 9, 10] [2, 1] 2 0))
        (.branch
          (.big [5, 9, 10] [0, 2, 1] 2 0)
          (.big [1, 5, 6, 7, 8, 10] [3, 2, 5, 1, 4] 1 0)
          (.big [1, 5, 6, 7, 8, 9, 10] [4, 3, 6, 2, 1, 5] 1 0)
          (.big [5, 8, 9, 10] [1, 3, 2] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [5, 8, 10] [2, 1] 2 0))
      (.big [1, 5, 6, 7, 10] [2, 4, 1, 3] 1 0)
      (.big [5, 6, 7, 10] [1, 3] 2 0))
    (.big [1, 5, 6, 10] [3, 1, 2] 1 0)
    (.big [5, 6, 10] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeTenEllipticPart12 :
    extTreeTenEllipticPart12.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0, -1]`. -/
def extTreeTenEllipticPart13 : ExtTree :=
  .branch
    (.big [6, 7, 10] [1] 2 0)
    (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
    (.branch
      (.big [6, 7, 8, 10] [1, 2] 3 0)
      (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [8, 9, 10] [1, 2] 1 0)
        (.big [5, 6, 7, 8, 9, 10] [4, 2, 3, 1, 5] 1 0)
        (.big [0, 1, 5, 6, 7, 8, 9, 10] [3, 7, 2, 0, 4, 5, 1, 7, 5] 6 1)
        (.big [1, 5, 6, 7, 8, 9, 10] [2, 4, 6, 3, 1, 5] 1 0)
        (.big [6, 9, 10] [2, 1] 2 0))
      (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
      (.big [6, 7, 8, 10] [1, 3] 2 0))
    (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
    (.big [6, 7, 10] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0, -1]` is correct. -/
theorem check_extTreeTenEllipticPart13 :
    extTreeTenEllipticPart13.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 0, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0, 0]`. -/
def extTreeTenEllipticPart14 : ExtTree :=
  .branch
    (.big [6, 7, 10] [1, 2] 1 0)
    (.branch
      (.big [7, 8, 10] [1] 2 0)
      (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
      (.branch
        (.big [7, 8, 9, 10] [1, 2] 3 0)
        (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
        (.big [0, 1, 5, 6, 7, 8, 9, 10] [4, 5, 3, 2, 7, 1, 0, 6, 2, 0, 5] 6 3)
        (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
        (.big [7, 8, 9, 10] [1, 3] 2 0))
      (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
      (.big [7, 8, 10] [2] 1 0))
    (.branch
      (.big [7, 8, 10] [1, 2] 1 0)
      (.branch
        (.big [8, 9, 10] [1] 2 0)
        (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [2, 7, 5, 0, 1, 0, 6, 4, 3, 2, 8, 0, 2, 9, 6, 0] 9 3)
        (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
        (.big [8, 9, 10] [2] 1 0))
      (.branch
        (.big [8, 9, 10] [1, 2] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 5, 8, 9, 8, 3, 2, 9, 7, 6, 5, 4, 1, 9, 0, 5, 2, 10, 4, 9, 8, 6, 10, 7, 0, 9, 1, 4] 10 9)
        (.zero)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [8, 0, 1, 6, 3, 5, 1, 7, 6, 2, 4, 0, 1, 3, 4, 5, 4, 9, 2, 4, 3, 0, 7, 0, 8, 9, 5, 10, 8] 10 3)
        (.big [8, 9, 10] [0, 1, 2] 1 0))
      (.branch
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 2, 3, 5, 0, 7, 8, 5, 4, 1, 0, 10, 0, 9, 7, 3, 1] 9 4)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [3, 6, 5, 2, 7, 1, 8, 4, 1, 2, 0, 7, 6, 1, 4, 9, 10, 8, 3, 2, 0] 8 6)
        (.big [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] [7, 5, 0, 2, 6, 9, 4, 0, 8, 7, 2, 1, 3, 6, 2, 9, 0, 4] 1 0)
        (.big [7, 8, 9, 10] [1, 0, 2, 3] 2 0)
        (.big [8, 9, 10] [0] 2 1))
      (.big [7, 8, 10] [0, 1, 2] 1 0))
    (.branch
      (.branch
        (.big [8, 9, 10] [1] 2 0)
        (.big [8, 9, 10] [1] 2 0)
        (.big [8, 9, 10] [1, 0, 2] 1 0)
        (.big [8, 9, 10] [2] 1 0)
        (.big [8, 9, 10] [2] 1 0))
      (.branch
        (.big [8, 9, 10] [1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 3, 9, 5, 0, 8, 7, 4, 1, 8, 10, 2, 6, 1, 5, 4] 10 5)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 9, 3, 2, 5, 7, 1, 9, 1, 8, 1, 4, 0, 1, 8, 10, 3, 5, 9, 0, 6, 7, 1, 2, 4, 0, 9, 8] 4 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 2, 5, 3, 7, 1, 9, 10, 9, 8, 4, 10, 1, 0, 5, 10, 3, 7] 10 0)
        (.big [8, 9, 10] [2] 1 0))
      (.branch
        (.big [8, 9, 10] [1, 2] 1 0)
        (.big [1, 2, 3, 4, 5, 6, 7, 8, 10] [6, 1, 2, 0, 5, 6, 4, 2, 1, 8, 3, 8, 7, 5, 8, 4, 1] 7 4)
        (.big [0, 1, 4, 5, 6, 7, 8, 9, 10] [5, 8, 4, 3, 6, 1, 5, 0, 2, 7, 4, 7] 8 4)
        (.big [6, 7, 8, 9, 10] [1, 2, 4, 3, 0] 4 2)
        (.big [7, 8, 9, 10] [0, 1] 3 2))
      (.big [6, 7, 8, 10] [1, 0, 2, 3] 2 0)
      (.big [7, 8, 10] [0] 2 1))
    (.big [6, 7, 10] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeTenEllipticPart14 :
    extTreeTenEllipticPart14.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 0, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0, 1]`. -/
def extTreeTenEllipticPart15 : ExtTree :=
  .branch
    (.branch
      (.big [7, 8, 10] [1] 2 0)
      (.big [7, 8, 10] [1] 2 0)
      (.big [7, 8, 10] [1, 0, 2] 1 0)
      (.big [7, 8, 10] [2] 1 0)
      (.big [7, 8, 10] [2] 1 0))
    (.branch
      (.big [7, 8, 10] [1] 2 0)
      (.branch
        (.big [8, 9, 10] [1] 2 0)
        (.big [7, 8, 9, 10] [1, 2] 3 0)
        (.big [7, 8, 9, 10] [1, 2, 0, 3] 2 0)
        (.big [7, 8, 9, 10] [1, 3] 2 0)
        (.big [8, 9, 10] [2] 1 0))
      (.branch
        (.big [7, 8, 9, 10] [1, 2] 3 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [9, 5, 0, 3, 0, 6, 10, 1, 4, 1, 8, 2, 1, 5, 7, 6, 5, 2] 6 1)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [8, 2, 5, 3, 6, 1, 7, 4, 1, 2, 8, 0, 3, 1, 3, 10, 6, 0, 5, 7, 9, 0, 8] 6 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 3, 10, 8, 5, 1, 7, 3, 9, 6, 0, 4, 2, 8, 5, 3] 5 4)
        (.big [7, 8, 9, 10] [1, 3] 2 0))
      (.branch
        (.big [6, 9, 10] [2, 1] 2 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 10] [5, 3, 0, 6, 9, 5, 4, 7, 1, 2, 8, 9, 4, 9] 4 1)
        (.big [7, 8, 9, 10] [3, 1, 0] 2 1)
        (.big [7, 8, 9, 10] [1, 3] 2 0)
        (.big [8, 9, 10] [0] 2 1))
      (.big [7, 8, 10] [2] 1 0))
    (.branch
      (.big [7, 8, 10] [1, 2] 1 0)
      (.branch
        (.big [8, 9, 10] [1] 2 0)
        (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
        (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 10] [6, 4, 2, 5, 1, 7, 3, 6, 8, 9, 0, 1, 2, 6, 4, 9] 4 1)
        (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
        (.big [8, 9, 10] [2] 1 0))
      (.branch
        (.big [8, 9, 10] [1, 2] 1 0)
        (.big [0, 1, 4, 5, 6, 7, 8, 10] [4, 7, 3, 0, 5, 2, 1, 4, 5] 6 1)
        (.big [0, 1, 5, 6, 7, 8, 9, 10] [0, 3, 2, 4, 7, 0, 1, 5, 3] 6 5)
        (.big [5, 6, 7, 8, 9, 10] [1, 3, 0, 2, 5, 4] 5 1)
        (.big [6, 7, 8, 9, 10] [0, 1, 2] 4 3))
      (.branch
        (.big [6, 9, 10] [2, 1] 2 0)
        (.big [5, 6, 7, 8, 10] [1, 0, 2, 4, 3] 4 1)
        (.big [6, 7, 8, 9, 10] [0, 1, 2, 4] 3 2)
        (.big [6, 7, 8, 9, 10] [0, 1, 2] 4 3)
        (.big [8, 9, 10] [0] 2 1))
      (.big [6, 7, 8, 10] [0, 1] 3 2))
    (.big [5, 6, 7, 10] [1, 0, 2, 3] 2 0)
    (.big [6, 7, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeTenEllipticPart15 :
    extTreeTenEllipticPart15.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0]`. -/
def extTreeTenEllipticPart16 : ExtTree :=
  .branch
    (.big [5, 6, 10] [1, 2] 1 0)
    extTreeTenEllipticPart13
    extTreeTenEllipticPart14
    extTreeTenEllipticPart15
    (.big [5, 6, 10] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeTenEllipticPart16 :
    extTreeTenEllipticPart16.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart13
    check_extTreeTenEllipticPart14
    check_extTreeTenEllipticPart15
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 1]`. -/
def extTreeTenEllipticPart17 : ExtTree :=
  .branch
    (.branch
      (.big [6, 7, 10] [1] 2 0)
      (.big [6, 7, 10] [1] 2 0)
      (.big [6, 7, 10] [1, 0, 2] 1 0)
      (.big [6, 7, 10] [2] 1 0)
      (.big [6, 7, 10] [2] 1 0))
    (.branch
      (.big [6, 7, 10] [1] 2 0)
      (.branch
        (.big [7, 8, 10] [1] 2 0)
        (.big [6, 7, 8, 10] [1, 2] 3 0)
        (.big [6, 7, 8, 10] [1, 2, 0, 3] 2 0)
        (.big [6, 7, 8, 10] [1, 3] 2 0)
        (.big [7, 8, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 8, 10] [1, 2] 3 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [6, 7, 8, 9, 10] [1, 2, 3] 4 0)
          (.big [6, 7, 8, 9, 10] [2, 3, 1, 4, 0] 4 2)
          (.big [6, 7, 8, 9, 10] [1, 2, 4] 3 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [9, 7, 5, 3, 10, 2, 1, 6, 2, 8, 0, 4, 6, 5, 2, 3, 10] 8 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [8, 3, 5, 1, 6, 2, 5, 7, 6, 8, 6, 3, 2, 10, 5, 9, 8, 4, 1, 2, 3, 5, 7, 9, 0, 9, 2, 8, 4, 5] 8 2)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [3, 7, 2, 5, 6, 0, 4, 8, 1, 3, 8, 7, 0, 10, 9, 3, 0] 8 3)
          (.big [6, 9, 10] [2, 1] 2 0))
        (.branch
          (.big [5, 9, 10] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 10] [7, 5, 6, 3, 0, 1, 2, 4, 7, 8, 1, 6, 0, 9, 5, 1] 9 4)
          (.big [6, 7, 8, 9, 10] [1, 4, 2, 0] 3 2)
          (.big [6, 7, 8, 9, 10] [1, 2, 4] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [6, 7, 8, 10] [1, 3] 2 0))
      (.branch
        (.big [5, 8, 10] [2, 1] 2 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [5, 8, 9, 10] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [1, 5, 2, 3, 6, 0, 2, 7, 4, 10, 2, 9, 8, 1, 6, 10] 6 5)
          (.big [6, 7, 9, 10] [1, 0, 3, 1] 3 2)
          (.big [8, 9, 10] [2] 1 0))
        (.big [6, 7, 8, 10] [3, 1, 0] 2 1)
        (.big [6, 7, 8, 10] [1, 3] 2 0)
        (.big [7, 8, 10] [0] 2 1))
      (.big [6, 7, 10] [2] 1 0))
    (.branch
      (.big [6, 7, 10] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 10] [1] 2 0)
        (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [7, 8, 9, 10] [1, 2] 3 0)
          (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 10] [5, 3, 1, 8, 9, 7, 0, 2, 4, 6, 1, 7, 5] 2 1)
          (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
          (.big [7, 8, 9, 10] [1, 3] 2 0))
        (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
        (.big [7, 8, 10] [2] 1 0))
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [0, 1, 5, 6, 7, 10] [2, 0, 3, 1, 5, 4] 5 3)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [0, 1, 5, 6, 7, 10] [2, 0, 1, 3, 5] 4 3)
          (.big [0, 1, 5, 6, 7, 10] [2, 0, 1, 3, 5] 4 3)
          (.big [0, 1, 5, 6, 7, 8, 9, 10] [2, 4, 5, 1, 3, 0] 7 6)
          (.big [5, 9, 10] [0, 2, 1] 2 0))
        (.branch
          (.big [5, 9, 10] [2, 1] 2 0)
          (.big [0, 1, 5, 6, 7, 8, 10] [2, 4, 3, 0, 1] 6 5)
          (.big [5, 6, 7, 8, 9, 10] [0, 3, 2, 1, 5, 4] 5 3)
          (.big [5, 6, 7, 8, 9, 10] [0, 1, 2, 3] 5 4)
          (.big [8, 9, 10] [0] 2 1))
        (.big [5, 6, 7, 8, 10] [0, 1, 2] 4 3))
      (.big [0, 1, 5, 6, 7, 10] [2, 0, 1, 3] 5 4)
      (.big [5, 6, 7, 10] [0, 1] 3 2))
    (.big [0, 1, 5, 6, 10] [2, 0, 1] 4 3)
    (.big [5, 6, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeTenEllipticPart17 :
    extTreeTenEllipticPart17.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]`. -/
def extTreeTenEllipticPart18 : ExtTree :=
  .branch
    (.big [1, 5, 10] [1, 2] 1 0)
    extTreeTenEllipticPart12
    extTreeTenEllipticPart16
    extTreeTenEllipticPart17
    (.big [0, 5, 10] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 0]` is correct. -/
theorem check_extTreeTenEllipticPart18 :
    extTreeTenEllipticPart18.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart12
    check_extTreeTenEllipticPart16
    check_extTreeTenEllipticPart17
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1, -1]`. -/
def extTreeTenEllipticPart19 : ExtTree :=
  .branch
    (.big [5, 6, 10] [1] 2 0)
    (.big [1, 5, 6, 10] [2, 1, 3] 1 0)
    (.branch
      (.big [5, 6, 7, 10] [1, 2] 3 0)
      (.big [1, 5, 6, 7, 10] [2, 3, 1, 4] 1 0)
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [5, 6, 7, 8, 9, 10] [3, 5, 1, 0, 2, 5] 4 2)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [1, 3, 4, 5, 6, 10] [5, 3, 1, 2, 0, 2] 4 0)
          (.big [1, 3, 4, 5, 6, 10] [4, 3, 5, 1, 0, 2, 0] 4 2)
          (.big [0, 1, 4, 5, 6, 9, 10] [6, 3, 5, 4, 1, 2] 3 0)
          (.big [5, 9, 10] [2, 1] 2 0))
        (.branch
          (.big [4, 9, 10] [2, 1] 2 0)
          (.big [1, 5, 6, 7, 8, 10] [5, 1, 3, 4, 0, 2] 4 1)
          (.big [1, 5, 6, 7, 8, 10] [5, 3, 2, 1, 4] 1 0)
          (.big [5, 8, 9, 10] [1, 3, 2] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [5, 8, 10] [2, 1] 2 0))
      (.big [1, 5, 6, 7, 10] [2, 4, 1, 3] 1 0)
      (.big [5, 6, 7, 10] [1, 3] 2 0))
    (.big [1, 5, 6, 10] [3, 1, 2] 1 0)
    (.big [5, 6, 10] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1, -1]` is correct. -/
theorem check_extTreeTenEllipticPart19 :
    extTreeTenEllipticPart19.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1, 0]`. -/
def extTreeTenEllipticPart20 : ExtTree :=
  .branch
    (.big [5, 6, 10] [1, 2] 1 0)
    (.branch
      (.big [6, 7, 10] [1] 2 0)
      (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
      (.branch
        (.big [6, 7, 8, 10] [1, 2] 3 0)
        (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [5, 6, 7, 8, 9, 10] [4, 3, 1, 2, 5, 0] 5 1)
          (.big [1, 3, 4, 5, 6, 7, 8, 10] [4, 6, 1, 5, 7, 3, 4, 0, 2] 4 0)
          (.big [5, 6, 7, 8, 9, 10] [5, 1, 3, 4, 0, 2] 4 1)
          (.big [6, 9, 10] [2, 1] 2 0))
        (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
        (.big [6, 7, 8, 10] [1, 3] 2 0))
      (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
      (.big [6, 7, 10] [2] 1 0))
    (.branch
      (.big [6, 7, 10] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 10] [1] 2 0)
        (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [7, 8, 9, 10] [1, 2] 3 0)
          (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
          (.big [1, 3, 4, 5, 6, 7, 8, 10] [5, 7, 4, 1, 2, 3, 6, 0, 2] 6 4)
          (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
          (.big [7, 8, 9, 10] [1, 3] 2 0))
        (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
        (.big [7, 8, 10] [2] 1 0))
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [1, 3, 4, 5, 6, 7, 8, 9, 10] [4, 6, 1, 8, 5, 3, 2, 0, 2] 7 0)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [7, 9, 5, 4, 1, 8, 2, 6, 0, 3] 1 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 8, 2, 5, 7, 3, 1, 10, 8, 4, 0, 1, 7, 6, 10, 1, 2, 9, 10] 9 4)
          (.big [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] [7, 5, 0, 3, 9, 4, 6, 0, 8, 1, 2, 0, 3] 1 0)
          (.big [4, 9, 10] [0, 2, 1] 2 0))
        (.branch
          (.big [4, 9, 10] [2, 1] 2 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 10] [6, 1, 2, 5, 3, 9, 8, 7, 0, 4, 9, 2] 9 0)
          (.big [1, 3, 4, 5, 6, 7, 8, 9, 10] [6, 8, 5, 1, 2, 4, 7, 3, 0, 6, 8] 2 0)
          (.big [4, 8, 9, 10] [0, 1, 3, 2] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [4, 8, 10] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 8, 10] [2, 1] 2 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [4, 8, 9, 10] [2, 3, 1] 3 0)
          (.big [0, 1, 2, 3, 4, 5, 6, 7, 10] [6, 8, 5, 7, 3, 1, 4, 0, 1, 8, 4, 2] 8 7)
          (.big [4, 8, 9, 10] [2, 1, 3, 2] 3 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [1, 3, 4, 5, 6, 7, 9, 10] [1, 7, 4, 3, 2, 5, 0, 6, 7] 5 0)
          (.big [1, 3, 4, 5, 6, 7, 8, 10] [5, 4, 3, 1, 0, 7, 6, 2, 5, 0] 5 4)
          (.big [6, 7, 8, 9, 10] [1, 4, 3, 2, 4] 2 0)
          (.big [7, 8, 9, 10] [0, 1] 3 2))
        (.big [4, 7, 8, 10] [0, 1, 3, 2] 3 0)
        (.big [7, 8, 10] [0] 2 1))
      (.big [4, 7, 10] [0, 2, 1] 2 0))
    (.branch
      (.big [4, 7, 10] [2, 1] 2 0)
      (.branch
        (.big [7, 8, 10] [1] 2 0)
        (.big [4, 7, 8, 10] [2, 3, 1] 3 0)
        (.branch
          (.big [7, 8, 9, 10] [1, 2] 3 0)
          (.big [4, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
          (.big [1, 2, 3, 4, 5, 6, 8, 10] [7, 6, 5, 4, 3, 0, 7, 2, 0, 1] 4 2)
          (.big [4, 7, 8, 9, 10] [4, 2, 0, 3, 1] 4 3)
          (.big [7, 8, 9, 10] [1, 3] 2 0))
        (.big [4, 7, 8, 10] [2, 1, 3, 2] 3 0)
        (.big [7, 8, 10] [2] 1 0))
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [1, 2, 3, 4, 5, 6, 8, 10] [7, 3, 5, 2, 6, 1, 4, 0, 7] 1 0)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [0, 1, 5, 6, 7, 8, 10] [3, 6, 2, 0, 1, 4, 3] 5 4)
          (.big [0, 1, 4, 5, 6, 7, 8, 10] [4, 7, 5, 3, 2, 1, 6, 0, 4] 7 6)
          (.big [5, 6, 7, 8, 9, 10] [2, 1, 3, 5, 4, 5] 4 0)
          (.big [4, 9, 10] [0, 2, 1] 2 0))
        (.branch
          (.big [6, 9, 10] [2, 1] 2 0)
          (.big [5, 6, 7, 8, 10] [1, 2, 4, 3, 4] 3 0)
          (.big [6, 7, 8, 9, 10] [0, 1, 2, 4] 3 2)
          (.big [6, 7, 8, 9, 10] [0, 1, 2] 4 3)
          (.big [8, 9, 10] [0] 2 1))
        (.big [6, 7, 8, 10] [0, 1] 3 2))
      (.big [4, 6, 7, 10] [0, 1, 3, 2] 3 0)
      (.big [6, 7, 10] [0] 2 1))
    (.big [4, 6, 10] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1, 0]` is correct. -/
theorem check_extTreeTenEllipticPart20 :
    extTreeTenEllipticPart20.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1, 1]`. -/
def extTreeTenEllipticPart21 : ExtTree :=
  .branch
    (.big [4, 6, 10] [2, 1] 2 0)
    (.branch
      (.big [6, 7, 10] [1] 2 0)
      (.big [4, 6, 7, 10] [2, 3, 1] 3 0)
      (.branch
        (.big [6, 7, 8, 10] [1, 2] 3 0)
        (.big [4, 6, 7, 8, 10] [2, 3, 4, 1] 4 0)
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [4, 6, 7, 8, 9, 10] [5, 3, 2, 4, 1, 0] 5 1)
          (.big [0, 2, 3, 4, 5, 7, 9, 10] [5, 3, 1, 4, 2, 6, 7, 0, 4, 3] 1 0)
          (.big [4, 6, 7, 8, 9, 10] [2, 5, 3, 0, 4, 1] 5 4)
          (.big [6, 9, 10] [2, 1] 2 0))
        (.branch
          (.big [5, 9, 10] [2, 1] 2 0)
          (.big [4, 6, 7, 8, 10] [4, 2, 0, 1, 3] 1 0)
          (.big [6, 7, 8, 9, 10] [1, 4, 2, 0] 3 2)
          (.big [6, 7, 8, 9, 10] [1, 2, 4] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [6, 7, 8, 10] [1, 3] 2 0))
      (.big [4, 6, 7, 10] [2, 1, 3, 2] 3 0)
      (.big [6, 7, 10] [2] 1 0))
    (.branch
      (.big [6, 7, 10] [1, 2] 1 0)
      (.branch
        (.big [7, 8, 10] [1] 2 0)
        (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [7, 8, 9, 10] [1, 2] 3 0)
          (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
          (.big [0, 3, 4, 5, 7, 10] [1, 3, 0, 5, 2, 1, 4] 5 1)
          (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
          (.big [7, 8, 9, 10] [1, 3] 2 0))
        (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
        (.big [7, 8, 10] [2] 1 0))
      (.branch
        (.big [7, 8, 10] [1, 2] 1 0)
        (.branch
          (.big [8, 9, 10] [1] 2 0)
          (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
          (.big [1, 3, 4, 5, 8, 10] [3, 5, 0, 1, 4, 3, 2] 5 3)
          (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
          (.big [8, 9, 10] [2] 1 0))
        (.branch
          (.big [8, 9, 10] [1, 2] 1 0)
          (.big [0, 1, 5, 6, 9, 10] [2, 5, 1, 0, 3, 4] 5 3)
          (.big [0, 1, 5, 6, 7, 10] [2, 0, 1, 3, 5] 4 3)
          (.big [0, 1, 5, 6, 7, 10] [2, 1, 3, 5, 0, 3] 4 0)
          (.big [4, 9, 10] [0, 2, 1] 2 0))
        (.branch
          (.big [5, 9, 10] [2, 1] 2 0)
          (.big [0, 1, 5, 6, 9, 10] [2, 5, 1, 0, 3, 4] 5 3)
          (.big [0, 1, 5, 6, 7, 8, 10] [5, 2, 0, 6, 3, 1] 5 4)
          (.big [4, 8, 9, 10] [0, 1, 3, 2] 3 0)
          (.big [8, 9, 10] [0] 2 1))
        (.big [4, 8, 10] [0, 2, 1] 2 0))
      (.big [0, 1, 5, 6, 7, 10] [2, 0, 1, 3] 5 4)
      (.big [5, 6, 7, 10] [0, 1] 3 2))
    (.big [0, 1, 5, 6, 10] [2, 0, 1] 4 3)
    (.big [5, 6, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1, 1]` is correct. -/
theorem check_extTreeTenEllipticPart21 :
    extTreeTenEllipticPart21.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]`. -/
def extTreeTenEllipticPart22 : ExtTree :=
  .branch
    (.big [1, 5, 10] [1, 2] 1 0)
    extTreeTenEllipticPart19
    extTreeTenEllipticPart20
    extTreeTenEllipticPart21
    (.big [0, 5, 10] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0, 1]` is correct. -/
theorem check_extTreeTenEllipticPart22 :
    extTreeTenEllipticPart22.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart19
    check_extTreeTenEllipticPart20
    check_extTreeTenEllipticPart21
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]`. -/
def extTreeTenEllipticPart23 : ExtTree :=
  .branch
    (.big [3, 4, 10] [1, 2] 1 0)
    extTreeTenEllipticPart11
    extTreeTenEllipticPart18
    extTreeTenEllipticPart22
    (.big [3, 4, 10] [0, 1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 0]` is correct. -/
theorem check_extTreeTenEllipticPart23 :
    extTreeTenEllipticPart23.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart11
    check_extTreeTenEllipticPart18
    check_extTreeTenEllipticPart22
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -2]`. -/
def extTreeTenEllipticPart24 : ExtTree :=
  .branch
    (.big [0, 3, 5, 10] [1, 3] 2 0)
    (.big [4, 5, 10] [0, 2, 0] 2 1)
    (.branch
      (.big [4, 6, 10] [0, 2] 1 0)
      (.big [4, 6, 10] [0, 2, 0] 2 1)
      (.branch
        (.big [4, 7, 10] [0, 2] 1 0)
        (.big [4, 7, 10] [0, 2, 0] 2 1)
        (.branch
          (.big [4, 8, 10] [0, 2] 1 0)
          (.big [4, 8, 10] [0, 2, 0] 2 1)
          (.branch
            (.big [4, 9, 10] [0, 2] 1 0)
            (.big [4, 9, 10] [0, 2, 0] 2 1)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 10] [7, 3, 8, 5, 0, 4, 2, 6, 1, 5, 1] 7 5)
            (.big [4, 9, 10] [2, 0] 2 1)
            (.big [4, 9, 10] [2] 1 0))
          (.big [4, 8, 10] [2, 0] 2 1)
          (.big [4, 8, 10] [2] 1 0))
        (.big [4, 7, 10] [2, 0] 2 1)
        (.big [4, 7, 10] [2] 1 0))
      (.big [4, 6, 10] [2, 0] 2 1)
      (.big [4, 6, 10] [2] 1 0))
    (.big [4, 5, 10] [2, 0] 2 1)
    (.big [4, 5, 10] [2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -2]` is correct. -/
theorem check_extTreeTenEllipticPart24 :
    extTreeTenEllipticPart24.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 1, -2] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -1]`. -/
def extTreeTenEllipticPart25 : ExtTree :=
  .branch
    (.big [0, 3, 5, 10] [1, 3] 2 0)
    (.big [0, 2, 3, 5, 10] [1, 2, 4, 0, 3] 1 0)
    (.branch
      (.big [5, 6, 10] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 10] [1] 2 0)
        (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 10] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 3, 5, 6, 7, 10] [3, 5, 2, 1, 0, 1] 4 0)
            (.big [0, 3, 5, 6, 7, 10] [3, 5, 4, 1, 2, 0] 4 2)
            (.big [5, 6, 7, 8, 9, 10] [2, 3, 5, 1, 4] 1 0)
            (.big [6, 9, 10] [2, 1] 2 0))
          (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 10] [1, 3] 2 0))
        (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
        (.big [6, 7, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 10] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
            (.big [1, 3, 5, 6, 7, 8, 10] [4, 2, 6, 3, 1, 0, 5] 3 1)
            (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 3, 5, 6, 7, 8, 9, 10] [5, 3, 7, 4, 2, 1, 0, 1] 6 0)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 3, 5, 6, 7, 8, 9, 10] [3, 7, 1, 0, 5, 8, 4, 6, 2, 1] 2 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [8, 6, 5, 1, 3, 1, 7, 10, 1, 4, 9, 3, 1, 2, 3, 0, 9, 6, 8, 0, 3, 5] 8 3)
            (.big [1, 2, 3, 5, 6, 7, 8, 9, 10] [4, 6, 2, 3, 0, 8, 5, 2, 7, 2, 1] 8 7)
            (.big [4, 9, 10] [2, 1] 2 0))
          (.branch
            (.big [3, 9, 10] [2, 1] 2 0)
            (.big [0, 1, 2, 3, 5, 6, 7, 8, 10] [5, 0, 8, 4, 7, 6, 3, 1, 8, 0, 8] 2 0)
            (.big [1, 3, 5, 6, 7, 8, 9, 10] [5, 3, 2, 4, 7, 0, 1, 4, 5, 6] 1 0)
            (.big [4, 8, 9, 10] [1, 3, 2] 3 0)
            (.big [8, 9, 10] [0] 2 1))
          (.big [4, 8, 10] [2, 1] 2 0))
        (.branch
          (.big [3, 8, 10] [2, 1] 2 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [3, 8, 9, 10] [2, 3, 1] 3 0)
            (.big [0, 2, 3, 5, 6, 7, 10] [4, 6, 2, 5, 6, 0, 3, 2, 3] 2 1)
            (.big [4, 8, 9, 10] [1, 2, 3, 1] 3 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 3, 5, 6, 7, 8, 10] [1, 6, 3, 2, 0, 4, 1] 5 4)
            (.big [0, 3, 5, 6, 7, 8, 10] [2, 4, 0, 6, 3, 1, 5, 2, 4] 3 2)
            (.big [4, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
            (.big [7, 8, 9, 10] [0, 1] 3 2))
          (.big [4, 7, 8, 10] [1, 3, 2] 3 0)
          (.big [7, 8, 10] [0] 2 1))
        (.big [4, 7, 10] [2, 1] 2 0))
      (.branch
        (.big [3, 7, 10] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [3, 7, 8, 10] [2, 3, 1] 3 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [3, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
            (.big [1, 2, 3, 5, 6, 7, 8, 10] [6, 3, 2, 0, 7, 5, 4, 2, 4] 2 1)
            (.big [4, 7, 8, 9, 10] [4, 2, 1, 3, 1] 3 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [4, 7, 8, 10] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 3, 5, 6, 8, 10] [5, 2, 4, 3, 1, 4, 0] 5 4)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 3, 5, 6, 9, 10] [5, 3, 1, 2, 0, 4, 5] 1 0)
            (.big [0, 3, 5, 6, 7, 10] [3, 5, 2, 4, 1, 0, 3] 2 0)
            (.big [4, 6, 7, 8, 9, 10] [3, 1, 2, 5, 4] 5 0)
            (.big [4, 9, 10] [2, 1] 2 0))
          (.big [4, 6, 7, 8, 10] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 10] [0, 1] 3 2))
        (.big [4, 6, 7, 10] [1, 3, 2] 3 0)
        (.big [6, 7, 10] [0] 2 1))
      (.big [4, 6, 10] [2, 1] 2 0))
    (.big [0, 2, 3, 5, 10] [1, 2, 3, 0, 4] 1 0)
    (.big [0, 3, 5, 10] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, -1]` is correct. -/
theorem check_extTreeTenEllipticPart25 :
    extTreeTenEllipticPart25.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 1, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 0]`. -/
def extTreeTenEllipticPart26 : ExtTree :=
  .branch
    (.big [0, 3, 5, 10] [1, 3] 2 0)
    (.big [1, 3, 4, 5, 10] [3, 4, 1, 0] 2 1)
    (.branch
      (.big [5, 6, 10] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 10] [1] 2 0)
        (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 10] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 3, 4, 5, 6, 10] [4, 3, 5, 1, 0] 2 1)
            (.big [1, 3, 4, 5, 6, 10] [4, 5, 3, 1, 0] 2 1)
            (.big [1, 3, 4, 5, 6, 10] [5, 3, 4, 1, 0] 2 1)
            (.big [6, 9, 10] [2, 1] 2 0))
          (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 10] [1, 3] 2 0))
        (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
        (.big [6, 7, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 10] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
            (.big [1, 3, 4, 5, 6, 7, 10] [5, 4, 6, 3, 1, 0] 2 1)
            (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [0, 1, 3, 4, 6, 7, 8, 10] [2, 6, 7, 1, 0, 5, 3] 5 4)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 1, 3, 4, 9, 10] [2, 0, 1, 5, 3] 5 4)
            (.big [0, 1, 2, 3, 4, 5, 6, 8, 10] [3, 4, 0, 7, 8, 5, 1, 2, 3, 0, 3] 6 0)
            (.big [0, 1, 3, 4, 6, 9, 10] [5, 2, 0, 6, 4, 1, 3, 5] 6 3)
            (.big [3, 9, 10] [0, 2, 1] 2 0))
          (.branch
            (.big [3, 9, 10] [2, 1] 2 0)
            (.big [0, 1, 3, 4, 9, 10] [2, 1, 0, 5, 3] 5 4)
            (.big [0, 1, 3, 4, 6, 8, 10] [5, 2, 4, 1, 0, 6, 3] 6 5)
            (.big [3, 8, 9, 10] [0, 1, 3, 2] 3 0)
            (.big [8, 9, 10] [0] 2 1))
          (.big [3, 8, 10] [0, 2, 1] 2 0))
        (.branch
          (.big [3, 8, 10] [2, 1] 2 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [3, 8, 9, 10] [2, 3, 1] 3 0)
            (.big [0, 1, 3, 4, 7, 10] [2, 1, 0, 3, 5, 3] 5 4)
            (.big [3, 8, 9, 10] [2, 1, 3, 2] 3 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 1, 3, 4, 6, 7, 9, 10] [2, 7, 1, 4, 5, 0, 3] 7 6)
            (.big [0, 1, 3, 4, 6, 7, 10] [2, 4, 5, 1, 0, 6, 3] 6 5)
            (.big [3, 7, 8, 9, 10] [0, 2, 1, 4, 3] 4 0)
            (.big [7, 8, 9, 10] [0, 1] 3 2))
          (.big [3, 7, 8, 10] [0, 1, 3, 2] 3 0)
          (.big [7, 8, 10] [0] 2 1))
        (.big [3, 7, 10] [0, 2, 1] 2 0))
      (.branch
        (.big [3, 7, 10] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [3, 7, 8, 10] [2, 3, 1] 3 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [3, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
            (.big [0, 1, 3, 4, 7, 8, 10] [2, 5, 0, 1, 6, 3] 6 4)
            (.big [3, 4, 7, 8, 9, 10] [1, 5, 0, 3, 2, 4] 2 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [3, 7, 8, 10] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [0, 1, 3, 4, 8, 10] [2, 5, 1, 3, 4, 0] 5 3)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 1, 3, 4, 6, 9, 10] [2, 0, 6, 4, 1, 3] 6 5)
            (.big [0, 3, 4, 5, 6, 10] [4, 3, 5, 1, 2, 0, 4] 1 0)
            (.big [3, 6, 7, 8, 9, 10] [3, 2, 0, 1, 5, 4] 5 0)
            (.big [3, 9, 10] [0, 2, 1] 2 0))
          (.branch
            (.big [6, 9, 10] [2, 1] 2 0)
            (.big [3, 6, 7, 8, 10] [1, 0, 2, 4, 3] 4 0)
            (.big [6, 7, 8, 9, 10] [0, 1, 2, 4] 3 2)
            (.big [6, 7, 8, 9, 10] [0, 1, 2] 4 3)
            (.big [8, 9, 10] [0] 2 1))
          (.big [6, 7, 8, 10] [0, 1] 3 2))
        (.big [3, 6, 7, 10] [0, 1, 3, 2] 3 0)
        (.big [6, 7, 10] [0] 2 1))
      (.big [3, 6, 10] [0, 2, 1] 2 0))
    (.big [0, 2, 3, 5, 10] [1, 2, 3, 0, 4] 1 0)
    (.big [0, 3, 5, 10] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1, 0]` is correct. -/
theorem check_extTreeTenEllipticPart26 :
    extTreeTenEllipticPart26.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 1, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]`. -/
def extTreeTenEllipticPart27 : ExtTree :=
  .branch
    extTreeTenEllipticPart24
    extTreeTenEllipticPart25
    extTreeTenEllipticPart26
    (.big [0, 1, 3, 4, 10] [2, 0, 1] 4 3)
    (.big [3, 4, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0, 1]` is correct. -/
theorem check_extTreeTenEllipticPart27 :
    extTreeTenEllipticPart27.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeTenEllipticPart24
    check_extTreeTenEllipticPart25
    check_extTreeTenEllipticPart26
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]`. -/
def extTreeTenEllipticPart28 : ExtTree :=
  .branch
    (.big [1, 3, 10] [1, 2] 1 0)
    extTreeTenEllipticPart7
    extTreeTenEllipticPart23
    extTreeTenEllipticPart27
    (.big [0, 3, 10] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 0]` is correct. -/
theorem check_extTreeTenEllipticPart28 :
    extTreeTenEllipticPart28.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart7
    check_extTreeTenEllipticPart23
    check_extTreeTenEllipticPart27
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, -1]`. -/
def extTreeTenEllipticPart29 : ExtTree :=
  .branch
    (.big [0, 2, 5, 10] [1, 3] 2 0)
    (.big [1, 2, 3, 4, 5, 10] [2, 3, 4, 5] 1 0)
    (.branch
      (.big [5, 6, 10] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 10] [1] 2 0)
        (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 10] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 2, 5, 6, 7, 10] [5, 3, 1, 0, 2, 0] 4 2)
            (.big [1, 2, 3, 4, 5, 6, 10] [2, 5, 3, 6, 4] 1 0)
            (.big [1, 2, 3, 4, 5, 6, 10] [3, 6, 5, 4, 2] 1 0)
            (.big [6, 9, 10] [2, 1] 2 0))
          (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 10] [1, 3] 2 0))
        (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
        (.big [6, 7, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 10] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
            (.big [1, 2, 3, 4, 7, 10] [2, 5, 4, 3, 1, 0] 4 1)
            (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 8, 10] [5, 4, 2, 3, 1, 0] 4 1)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 2, 3, 4, 9, 10] [3, 5, 1, 4, 2, 0] 2 1)
            (.big [1, 2, 3, 4, 5, 7, 10] [5, 6, 3, 4, 2, 0, 1] 4 0)
            (.big [0, 2, 3, 4, 5, 7, 10] [6, 4, 5, 3, 1, 0, 2] 4 0)
            (.big [4, 9, 10] [2, 1] 2 0))
          (.branch
            (.big [2, 9, 10] [2, 1] 2 0)
            (.big [0, 1, 2, 3, 4, 5, 10] [6, 4, 2, 5, 3, 0] 3 1)
            (.big [1, 2, 3, 4, 8, 10] [5, 2, 3, 4, 1, 0] 3 1)
            (.big [4, 8, 9, 10] [1, 3, 2] 3 0)
            (.big [8, 9, 10] [0] 2 1))
          (.big [4, 8, 10] [2, 1] 2 0))
        (.branch
          (.big [2, 8, 10] [2, 1] 2 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [2, 8, 9, 10] [2, 3, 1] 3 0)
            (.big [1, 2, 3, 4, 7, 10] [5, 4, 3, 2, 1, 0] 5 1)
            (.big [4, 8, 9, 10] [1, 2, 3, 1] 3 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 3, 4, 9, 10] [5, 2, 3, 4, 1, 0] 4 1)
            (.big [1, 2, 3, 4, 7, 10] [5, 4, 3, 2, 1, 0] 5 1)
            (.big [4, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
            (.big [7, 8, 9, 10] [0, 1] 3 2))
          (.big [4, 7, 8, 10] [1, 3, 2] 3 0)
          (.big [7, 8, 10] [0] 2 1))
        (.big [4, 7, 10] [2, 1] 2 0))
      (.branch
        (.big [2, 7, 10] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [2, 7, 8, 10] [2, 3, 1] 3 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [2, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
            (.big [0, 2, 3, 4, 6, 10] [5, 1, 3, 0, 4, 2] 3 0)
            (.big [4, 7, 8, 9, 10] [4, 2, 0, 1, 3] 4 1)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [4, 7, 8, 10] [1, 2, 3, 1] 3 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [0, 2, 4, 5, 6, 8, 10] [6, 4, 1, 2, 5, 3] 4 0)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 3, 4, 6, 9, 10] [6, 5, 2, 3, 1, 4] 5 0)
            (.big [1, 2, 3, 4, 5, 6, 10] [2, 6, 5, 3, 4, 1] 6 0)
            (.big [3, 4, 6, 7, 8, 9, 10] [3, 4, 6, 2, 1, 5] 1 0)
            (.big [4, 9, 10] [2, 1] 2 0))
          (.big [4, 6, 7, 8, 10] [1, 2, 4, 3] 4 0)
          (.big [6, 7, 8, 10] [0, 1] 3 2))
        (.big [4, 6, 7, 10] [1, 3, 2] 3 0)
        (.big [6, 7, 10] [0] 2 1))
      (.big [4, 6, 10] [2, 1] 2 0))
    (.big [0, 2, 3, 4, 5, 10] [1, 3, 4, 5] 2 0)
    (.big [0, 2, 5, 10] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, -1]` is correct. -/
theorem check_extTreeTenEllipticPart29 :
    extTreeTenEllipticPart29.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 1, 0, -1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0]`. -/
def extTreeTenEllipticPart30 : ExtTree :=
  .branch
    (.big [0, 2, 5, 10] [1, 3] 2 0)
    (.big [0, 2, 3, 5, 10] [1, 2, 4, 0, 3] 2 0)
    (.branch
      (.big [5, 6, 10] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 10] [1] 2 0)
        (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 10] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 2, 5, 6, 9, 10] [1, 3, 5, 2, 0, 2] 4 0)
            (.big [0, 1, 2, 3, 5, 6, 10] [5, 6, 3, 2, 4, 1] 2 0)
            (.big [5, 6, 7, 8, 9, 10] [3, 2, 5, 1, 4] 1 0)
            (.big [6, 9, 10] [2, 1] 2 0))
          (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 10] [1, 3] 2 0))
        (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
        (.big [6, 7, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 10] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
            (.big [1, 2, 5, 6, 7, 8, 10] [4, 6, 3, 5, 2, 1, 0] 3 1)
            (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 5, 6, 7, 8, 9, 10] [5, 3, 4, 7, 2, 1, 0, 1] 6 0)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] [7, 6, 9, 8, 5, 3, 2, 1, 4] 2 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 3, 8, 3, 2, 3, 5, 7, 1, 10, 0, 2, 8, 7, 4, 0, 4] 9 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [6, 2, 8, 10, 5, 3, 1, 4, 2, 7, 0, 9] 4 2)
            (.big [2, 9, 10] [0, 2, 1] 2 0))
          (.branch
            (.big [2, 9, 10] [2, 1] 2 0)
            (.big [1, 2, 3, 5, 6, 7, 8, 10] [5, 7, 6, 1, 2, 0, 4, 7, 3, 0] 3 2)
            (.big [1, 2, 3, 5, 6, 7, 8, 9, 10] [6, 4, 3, 5, 1, 0, 8, 2, 7, 1] 7 0)
            (.big [2, 8, 9, 10] [0, 1, 3, 2] 3 0)
            (.big [8, 9, 10] [0] 2 1))
          (.big [2, 8, 10] [0, 2, 1] 2 0))
        (.branch
          (.big [2, 8, 10] [2, 1] 2 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [2, 8, 9, 10] [2, 3, 1] 3 0)
            (.big [0, 1, 2, 3, 5, 6, 7, 10] [5, 6, 4, 3, 1, 6, 7, 2, 4] 2 0)
            (.big [2, 8, 9, 10] [2, 1, 3, 2] 3 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 3, 5, 6, 7, 10] [2, 6, 4, 3, 1, 5, 0, 6] 2 0)
            (.big [0, 2, 3, 5, 6, 7, 8, 10] [4, 5, 1, 2, 3, 7, 0, 6, 5] 7 0)
            (.big [2, 7, 8, 9, 10] [2, 0, 1, 4, 3] 4 0)
            (.big [7, 8, 9, 10] [0, 1] 3 2))
          (.big [2, 7, 8, 10] [0, 1, 3, 2] 3 0)
          (.big [7, 8, 10] [0] 2 1))
        (.big [2, 7, 10] [0, 2, 1] 2 0))
      (.branch
        (.big [2, 7, 10] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [2, 7, 8, 10] [2, 3, 1] 3 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [2, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
            (.big [0, 2, 3, 5, 6, 8, 10] [5, 1, 0, 3, 2, 6, 0, 4] 2 0)
            (.big [2, 7, 8, 9, 10] [2, 4, 0, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [2, 7, 8, 10] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 5, 6, 7, 10] [1, 5, 2, 0, 3, 1] 4 3)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 5, 6, 9, 10] [5, 3, 1, 2, 4, 0, 5] 1 0)
            (.big [0, 2, 5, 6, 7, 10] [3, 2, 5, 4, 1, 0, 3] 2 0)
            (.big [5, 6, 7, 8, 9, 10] [1, 3, 2, 5, 0, 4] 5 2)
            (.big [2, 9, 10] [0, 2, 1] 2 0))
          (.branch
            (.big [6, 9, 10] [2, 1] 2 0)
            (.big [5, 6, 7, 8, 10] [2, 1, 4, 0, 3] 4 1)
            (.big [6, 7, 8, 9, 10] [0, 1, 2, 4] 3 2)
            (.big [6, 7, 8, 9, 10] [0, 1, 2] 4 3)
            (.big [8, 9, 10] [0] 2 1))
          (.big [6, 7, 8, 10] [0, 1] 3 2))
        (.big [2, 6, 7, 10] [0, 1, 3, 2] 3 0)
        (.big [6, 7, 10] [0] 2 1))
      (.big [2, 6, 10] [0, 2, 1] 2 0))
    (.big [0, 2, 3, 5, 10] [1, 2, 3, 0, 4] 2 0)
    (.big [0, 2, 5, 10] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 0]` is correct. -/
theorem check_extTreeTenEllipticPart30 :
    extTreeTenEllipticPart30.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 1, 0, 0] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 1]`. -/
def extTreeTenEllipticPart31 : ExtTree :=
  .branch
    (.big [0, 2, 5, 10] [1, 3] 2 0)
    (.big [0, 2, 3, 4, 5, 10] [1, 0, 2, 4, 5] 3 0)
    (.branch
      (.big [5, 6, 10] [1, 2] 1 0)
      (.branch
        (.big [6, 7, 10] [1] 2 0)
        (.big [5, 6, 7, 10] [2, 1, 3] 1 0)
        (.branch
          (.big [6, 7, 8, 10] [1, 2] 3 0)
          (.big [5, 6, 7, 8, 10] [2, 3, 1, 4] 1 0)
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [1, 2, 4, 5, 6, 9, 10] [6, 4, 5, 1, 2, 3] 5 0)
            (.big [1, 2, 3, 4, 5, 6, 10] [6, 4, 2, 1, 3, 5] 6 0)
            (.big [1, 2, 5, 6, 9, 10] [5, 3, 1, 0, 2, 1] 4 2)
            (.big [6, 9, 10] [2, 1] 2 0))
          (.big [5, 6, 7, 8, 10] [2, 4, 1, 3] 1 0)
          (.big [6, 7, 8, 10] [1, 3] 2 0))
        (.big [5, 6, 7, 10] [3, 1, 2] 1 0)
        (.big [6, 7, 10] [2] 1 0))
      (.branch
        (.big [6, 7, 10] [1, 2] 1 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
            (.big [0, 2, 3, 5, 6, 7, 10] [6, 2, 5, 1, 4, 0, 3] 2 0)
            (.big [6, 7, 8, 9, 10] [2, 4, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [6, 7, 8, 10] [3, 1, 2] 1 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [1, 2, 3, 4, 8, 10] [1, 2, 5, 0, 4, 3, 1] 4 3)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [0, 2, 3, 4, 5, 9, 10] [1, 6, 3, 5, 0, 2, 4, 6] 3 2)
            (.big [0, 2, 3, 4, 5, 6, 7, 10] [3, 4, 6, 7, 2, 1, 5, 0, 3] 4 0)
            (.big [1, 2, 3, 4, 5, 7, 9, 10] [5, 2, 1, 4, 7, 0, 6, 1, 3] 6 1)
            (.big [2, 9, 10] [0, 2, 1] 2 0))
          (.branch
            (.big [4, 9, 10] [2, 1] 2 0)
            (.big [0, 2, 3, 4, 5, 10] [3, 1, 2, 4, 5, 0, 3] 4 0)
            (.big [1, 2, 3, 4, 7, 8, 10] [3, 2, 6, 5, 3, 0, 4, 1, 2] 6 1)
            (.big [2, 8, 9, 10] [0, 1, 3, 2] 3 0)
            (.big [8, 9, 10] [0] 2 1))
          (.big [2, 8, 10] [0, 2, 1] 2 0))
        (.branch
          (.big [4, 8, 10] [2, 1] 2 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [4, 8, 9, 10] [2, 3, 1] 3 0)
            (.big [1, 2, 3, 4, 5, 10] [4, 5, 2, 1, 3, 0, 5] 4 0)
            (.big [4, 8, 9, 10] [2, 1, 3, 2] 3 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [2, 4, 6, 7, 9, 10] [5, 1, 0, 3, 4, 5, 4] 5 2)
            (.big [0, 2, 3, 4, 5, 6, 7, 10] [6, 7, 4, 5, 0, 2, 4, 3, 1] 6 2)
            (.big [6, 7, 8, 9, 10] [2, 1, 4, 0, 3] 4 1)
            (.big [7, 8, 9, 10] [0, 1] 3 2))
          (.big [2, 7, 8, 10] [0, 1, 3, 2] 3 0)
          (.big [7, 8, 10] [0] 2 1))
        (.big [2, 7, 10] [0, 2, 1] 2 0))
      (.branch
        (.big [4, 7, 10] [2, 1] 2 0)
        (.branch
          (.big [7, 8, 10] [1] 2 0)
          (.big [4, 7, 8, 10] [2, 3, 1] 3 0)
          (.branch
            (.big [7, 8, 9, 10] [1, 2] 3 0)
            (.big [4, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
            (.big [0, 1, 2, 3, 4, 5, 6, 8, 10] [7, 8, 6, 1, 3, 5, 2, 4] 8 0)
            (.big [2, 7, 8, 9, 10] [4, 2, 0, 1, 3] 1 0)
            (.big [7, 8, 9, 10] [1, 3] 2 0))
          (.big [4, 7, 8, 10] [2, 1, 3, 2] 3 0)
          (.big [7, 8, 10] [2] 1 0))
        (.branch
          (.big [7, 8, 10] [1, 2] 1 0)
          (.branch
            (.big [8, 9, 10] [1] 2 0)
            (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
            (.big [0, 2, 4, 5, 6, 8, 10] [2, 6, 4, 1, 3, 2, 5] 4 0)
            (.big [7, 8, 9, 10] [3, 1, 2] 1 0)
            (.big [8, 9, 10] [2] 1 0))
          (.branch
            (.big [8, 9, 10] [1, 2] 1 0)
            (.big [2, 4, 6, 8, 9, 10] [5, 2, 1, 0, 4, 5] 4 3)
            (.big [0, 2, 5, 6, 7, 10] [3, 5, 2, 4, 1, 0, 3] 2 0)
            (.big [0, 2, 5, 6, 9, 10] [1, 3, 5, 2, 0, 3, 0] 4 3)
            (.big [2, 9, 10] [0, 2, 1] 2 0))
          (.branch
            (.big [6, 9, 10] [2, 1] 2 0)
            (.big [5, 6, 7, 8, 10] [1, 2, 4, 0, 3] 4 2)
            (.big [6, 7, 8, 9, 10] [0, 1, 2, 4] 3 2)
            (.big [6, 7, 8, 9, 10] [0, 1, 2] 4 3)
            (.big [8, 9, 10] [0] 2 1))
          (.big [6, 7, 8, 10] [0, 1] 3 2))
        (.big [2, 6, 7, 10] [0, 1, 3, 2] 3 0)
        (.big [6, 7, 10] [0] 2 1))
      (.big [2, 6, 10] [0, 2, 1] 2 0))
    (.big [0, 2, 3, 4, 5, 10] [1, 2, 0, 3, 4] 5 2)
    (.big [0, 2, 5, 10] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0, 1]` is correct. -/
theorem check_extTreeTenEllipticPart31 :
    extTreeTenEllipticPart31.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 1, 0, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]`. -/
def extTreeTenEllipticPart32 : ExtTree :=
  .branch
    (.big [3, 4, 10] [1, 2] 1 0)
    extTreeTenEllipticPart29
    extTreeTenEllipticPart30
    extTreeTenEllipticPart31
    (.big [2, 4, 10] [0, 2, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 0]` is correct. -/
theorem check_extTreeTenEllipticPart32 :
    extTreeTenEllipticPart32.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 1, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart29
    check_extTreeTenEllipticPart30
    check_extTreeTenEllipticPart31
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 1]`. -/
def extTreeTenEllipticPart33 : ExtTree :=
  .branch
    (.big [2, 4, 10] [2, 1] 2 0)
    (.branch
      (.big [0, 2, 5, 10] [1, 3] 2 0)
      (.big [0, 2, 3, 5, 10] [1, 2, 4] 3 0)
      (.big [0, 2, 3, 5, 10] [1, 2, 3, 0, 4] 3 0)
      (.big [0, 2, 3, 5, 10] [1, 2, 3] 4 0)
      (.big [0, 2, 5, 10] [1, 2] 3 0))
    (.big [0, 2, 3, 4, 10] [1, 0, 4, 2, 0] 3 2)
    (.big [0, 1, 3, 4, 10] [2, 0, 1] 4 3)
    (.big [3, 4, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1, 1]` is correct. -/
theorem check_extTreeTenEllipticPart33 :
    extTreeTenEllipticPart33.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 1, 1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]`. -/
def extTreeTenEllipticPart34 : ExtTree :=
  .branch
    (.big [0, 2, 3, 10] [1, 3] 2 0)
    (.branch
      (.big [3, 4, 10] [1] 2 0)
      (.big [0, 2, 3, 4, 10] [1, 3, 4] 2 0)
      (.big [0, 2, 3, 4, 10] [1, 3, 4, 2, 0] 3 2)
      (.big [1, 3, 4, 10] [3, 1, 2] 1 0)
      (.big [3, 4, 10] [2] 1 0))
    extTreeTenEllipticPart32
    extTreeTenEllipticPart33
    (.big [0, 2, 3, 10] [1, 2] 3 0)

/-- The part of the certificate for the new rows that begin with `[0, 0, 1]` is correct. -/
theorem check_extTreeTenEllipticPart34 :
    extTreeTenEllipticPart34.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0, 1] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeTenEllipticPart32
    check_extTreeTenEllipticPart33
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0, 0]`. -/
def extTreeTenEllipticPart35 : ExtTree :=
  .branch
    (.big [1, 2, 10] [1, 2] 1 0)
    extTreeTenEllipticPart6
    extTreeTenEllipticPart28
    extTreeTenEllipticPart34
    (.big [0, 2, 10] [1, 2] 1 0)

/-- The part of the certificate for the new rows that begin with `[0, 0]` is correct. -/
theorem check_extTreeTenEllipticPart35 :
    extTreeTenEllipticPart35.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0, 0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    check_extTreeTenEllipticPart6
    check_extTreeTenEllipticPart28
    check_extTreeTenEllipticPart34
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[0]`. -/
def extTreeTenEllipticPart36 : ExtTree :=
  .branch
    (.big [0, 1, 10] [1] 2 0)
    (.big [0, 1, 10] [1, 0] 2 1)
    extTreeTenEllipticPart35
    (.big [0, 1, 10] [0, 1, 0] 2 1)
    (.big [0, 1, 10] [0, 1] 2 0)

/-- The part of the certificate for the new rows that begin with `[0]` is correct. -/
theorem check_extTreeTenEllipticPart36 :
    extTreeTenEllipticPart36.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [0] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeTenEllipticPart35
    (by decide +kernel)
    (by decide +kernel)

/-- The part of the certificate for the new rows that begin with `[1]`. -/
def extTreeTenEllipticPart37 : ExtTree :=
  .branch
    (.big [0, 1, 10] [1] 2 0)
    (.branch
      (.big [1, 2, 10] [1] 2 0)
      (.branch
        (.big [1, 3, 10] [1] 2 0)
        (.big [1, 2, 3, 10] [1, 2] 3 0)
        (.big [0, 1, 2, 3, 10] [2, 3, 0, 4] 2 1)
        (.big [1, 2, 3, 10] [1, 3] 2 0)
        (.big [0, 3, 10] [1] 2 0))
      (.branch
        (.big [1, 3, 10] [1] 2 0)
        (.big [0, 1, 2, 3, 10] [2, 3, 0, 4] 3 1)
        (.branch
          (.big [1, 3, 4, 10] [1, 2] 3 0)
          (.big [1, 2, 3, 4, 10] [1, 2, 3, 0, 4] 1 0)
          (.branch
            (.big [1, 5, 10] [1] 2 0)
            (.big [0, 1, 2, 3, 5, 10] [2, 3, 4, 5] 1 0)
            (.branch
              (.big [1, 5, 6, 10] [1, 2] 3 0)
              (.branch
                (.big [6, 7, 10] [1] 2 0)
                (.big [1, 5, 6, 7, 10] [1, 2, 3] 4 0)
                (.branch
                  (.big [6, 7, 8, 10] [1, 2] 3 0)
                  (.big [1, 5, 6, 7, 8, 10] [1, 2, 3, 4] 5 0)
                  (.branch
                    (.big [8, 9, 10] [1, 2] 1 0)
                    (.big [0, 5, 6, 9, 10] [2, 4, 1, 0, 3] 4 1)
                    (.big [0, 3, 5, 6, 10] [3, 4, 1, 0, 2] 1 0)
                    (.big [1, 5, 6, 9, 10] [1, 2, 4, 0] 4 3)
                    (.big [6, 9, 10] [2, 1] 2 0))
                  (.big [1, 5, 6, 7, 8, 10] [1, 2, 3, 5] 4 0)
                  (.big [6, 7, 8, 10] [1, 3] 2 0))
                (.big [1, 5, 6, 7, 10] [1, 2, 4] 3 0)
                (.big [6, 7, 10] [2] 1 0))
              (.branch
                (.big [6, 7, 10] [1, 2] 1 0)
                (.branch
                  (.big [7, 8, 10] [1] 2 0)
                  (.big [6, 7, 8, 10] [2, 1, 3] 1 0)
                  (.branch
                    (.big [7, 8, 9, 10] [1, 2] 3 0)
                    (.big [6, 7, 8, 9, 10] [2, 3, 1, 4] 1 0)
                    (.big [1, 5, 6, 7, 8, 10] [3, 5, 1, 0, 2, 5] 4 2)
                    (.big [0, 1, 7, 8, 9, 10] [3, 5, 0, 1] 4 2)
                    (.big [7, 8, 9, 10] [1, 3] 2 0))
                  (.big [0, 1, 7, 8, 10] [4, 0, 1] 3 2)
                  (.big [7, 8, 10] [2] 1 0))
                (.branch
                  (.big [7, 8, 10] [1, 2] 1 0)
                  (.branch
                    (.big [8, 9, 10] [1] 2 0)
                    (.big [7, 8, 9, 10] [2, 1, 3] 1 0)
                    (.big [0, 3, 5, 6, 7, 8, 10] [5, 3, 6, 4, 1, 0, 2] 1 0)
                    (.big [0, 1, 8, 9, 10] [4, 0, 1] 3 2)
                    (.big [8, 9, 10] [2] 1 0))
                  (.branch
                    (.big [8, 9, 10] [1, 2] 1 0)
                    (.big [0, 1, 3, 5, 6, 7, 8, 9, 10] [2, 7, 5, 4, 3, 0, 6, 8, 1] 8 3)
                    (.big [0, 1, 2, 3, 5, 6, 8, 10] [3, 6, 4, 0, 2, 1, 0, 7, 5, 2] 7 4)
                    (.big [1, 3, 5, 6, 7, 8, 9, 10] [3, 5, 1, 7, 4, 0, 6, 1, 2] 6 0)
                    (.big [1, 9, 10] [2, 1] 2 0))
                  (.branch
                    (.big [0, 9, 10] [2, 1] 2 0)
                    (.big [0, 1, 2, 3, 5, 6, 7, 8, 10] [5, 3, 8, 0, 6, 4, 2, 7] 8 1)
                    (.big [1, 5, 6, 7, 8, 9, 10] [2, 3, 6, 4, 0, 3, 5, 1] 4 0)
                    (.big [1, 8, 9, 10] [1, 3, 2] 3 0)
                    (.big [8, 9, 10] [0] 2 1))
                  (.big [1, 8, 10] [2, 1] 2 0))
                (.branch
                  (.big [0, 8, 10] [2, 1] 2 0)
                  (.branch
                    (.big [8, 9, 10] [1] 2 0)
                    (.big [0, 8, 9, 10] [2, 3, 1] 3 0)
                    (.big [0, 1, 3, 5, 6, 7, 10] [2, 4, 3, 0, 5, 6, 1] 5 3)
                    (.big [0, 1, 8, 9, 10] [4, 0, 1] 3 2)
                    (.big [8, 9, 10] [2] 1 0))
                  (.branch
                    (.big [8, 9, 10] [1, 2] 1 0)
                    (.big [0, 1, 5, 6, 7, 8, 10] [6, 3, 2, 0, 4, 1] 5 4)
                    (.big [0, 1, 5, 6, 7, 8, 9, 10] [4, 2, 3, 7, 0, 5, 1] 6 5)
                    (.big [1, 7, 8, 9, 10] [1, 2, 4, 3] 4 0)
                    (.big [7, 8, 9, 10] [0, 1] 3 2))
                  (.big [1, 7, 8, 10] [1, 3, 2] 3 0)
                  (.big [7, 8, 10] [0] 2 1))
                (.big [1, 7, 10] [2, 1] 2 0))
              (.branch
                (.big [0, 7, 10] [2, 1] 2 0)
                (.branch
                  (.big [7, 8, 10] [1] 2 0)
                  (.big [0, 7, 8, 10] [2, 3, 1] 3 0)
                  (.branch
                    (.big [7, 8, 9, 10] [1, 2] 3 0)
                    (.big [0, 7, 8, 9, 10] [2, 3, 4, 1] 4 0)
                    (.big [1, 2, 5, 6, 8, 10] [4, 2, 3, 0, 1, 3, 5] 3 1)
                    (.big [0, 1, 7, 8, 9, 10] [3, 5, 0, 1] 4 2)
                    (.big [7, 8, 9, 10] [1, 3] 2 0))
                  (.big [0, 1, 7, 8, 10] [4, 0, 1] 3 2)
                  (.big [7, 8, 10] [2] 1 0))
                (.big [1, 5, 6, 7, 10] [1, 4, 2, 0] 3 2)
                (.big [1, 5, 6, 7, 10] [1, 2, 4] 3 0)
                (.big [6, 7, 10] [0] 2 1))
              (.big [1, 5, 6, 10] [1, 3] 2 0))
            (.big [0, 1, 2, 3, 5, 10] [2, 3, 4, 5] 1 0)
            (.big [0, 5, 10] [1] 2 0))
          (.big [1, 2, 3, 4, 10] [1, 2, 4, 0, 3] 1 0)
          (.big [1, 3, 4, 10] [1, 3] 2 0))
        (.big [0, 2, 3, 10] [1, 2, 0, 3] 1 0)
        (.big [0, 3, 10] [1] 2 0))
      (.branch
        (.big [1, 3, 10] [1] 2 0)
        (.big [0, 2, 3, 10] [1, 3] 2 0)
        (.big [0, 2, 3, 10] [1, 2, 0, 3] 2 0)
        (.big [0, 2, 3, 10] [1, 2] 3 0)
        (.big [0, 3, 10] [1] 2 0))
      (.big [0, 2, 10] [1] 2 0))
    (.big [0, 1, 10] [0, 1] 2 0)
    (.big [0, 1, 10] [0] 2 1)
    (.big [0, 1, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[1]` is correct. -/
theorem check_extTreeTenEllipticPart37 :
    extTreeTenEllipticPart37.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [1] = true :=
  by decide +kernel

/-- The part of the certificate for the new rows that begin with `[2]`. -/
def extTreeTenEllipticPart38 : ExtTree :=
  .branch
    (.branch
      (.big [1, 2, 10] [1] 2 0)
      (.big [1, 2, 10] [1] 2 0)
      (.big [0, 1, 2, 10] [2, 3] 1 0)
      (.big [0, 2, 10] [1] 2 0)
      (.big [0, 2, 10] [1] 2 0))
    (.big [0, 1, 10] [0] 2 1)
    (.big [0, 1, 10] [0] 2 1)
    (.big [0, 1, 10] [0] 2 1)
    (.big [0, 1, 10] [0] 2 1)

/-- The part of the certificate for the new rows that begin with `[2]` is correct. -/
theorem check_extTreeTenEllipticPart38 :
    extTreeTenEllipticPart38.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [2] = true :=
  by decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type elliptic `E₈`. -/
def extTreeTenElliptic : ExtTree :=
  .branch
    (.branch
      (.big [0, 1, 10] [1] 2 0)
      (.big [0, 1, 10] [1] 2 0)
      (.big [0, 1, 10] [1, 0] 2 1)
      (.big [0, 1, 10] [2] 1 0)
      (.big [0, 1, 10] [2] 1 0))
    (.branch
      (.big [0, 1, 10] [1] 2 0)
      (.big [0, 1, 10] [1] 2 0)
      (.big [0, 1, 10] [1, 0, 1] 2 0)
      (.big [0, 1, 10] [2] 1 0)
      (.big [0, 1, 10] [2] 1 0))
    extTreeTenEllipticPart36
    extTreeTenEllipticPart37
    extTreeTenEllipticPart38

/-- The certificate for the one-vertex extensions of type elliptic `E₈` is correct. -/
theorem check_extTreeTenElliptic :
    extTreeTenElliptic.check (repRows .ellipticE₈)
      (ExceptionalType.rank .ellipticE₈) [] [] = true :=
  ExtTree.check_branch (by decide)
    (by decide +kernel)
    (by decide +kernel)
    check_extTreeTenEllipticPart36
    check_extTreeTenEllipticPart37
    check_extTreeTenEllipticPart38

end Cluster.Quiv
